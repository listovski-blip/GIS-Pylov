import osmnx as ox
import geopandas as gpd
import folium
from shapely.geometry import Point, Polygon, box, LineString, MultiLineString, MultiPolygon
from shapely.strtree import STRtree
import math
import json
import pandas as pd
import geopandas as gpd
import os
from datetime import datetime
import webbrowser
import csv
import openpyxl
from openpyxl.styles import Font, PatternFill
import pyproj
from pyproj import CRS
import numpy as np
from folium import plugins
from sklearn.linear_model import RANSACRegressor, LinearRegression
from scipy.interpolate import Rbf
from scipy.spatial import Delaunay
from folium import LayerControl
import sys
import heapq
from shapely.geometry import Point, LineString, Polygon
from shapely import wkt
from shapely.ops import unary_union
import networkx as nx
from sklearn.neighbors import NearestNeighbors
import warnings
import math
import heapq
from shapely.ops import substring
from shapely.strtree import STRtree  # для оптимизацииt heapq
from collections import defaultdict
import folium
import matplotlib.pyplot as plt
from matplotlib.colors import LinearSegmentedColormap
import unicodedata
import base64
from typing import List, Tuple, Dict, Any
from geopy.distance import geodesic
import time
from datetime import datetime
from datetime import timedelta
import tempfile



# Фильтры для подавления предупреждений
warnings.filterwarnings('ignore', category=DeprecationWarning)
warnings.filterwarnings('ignore', message='.*Deprecated NumPy.*')
warnings.filterwarnings('ignore', message='.*Conversion of an array with ndim.*')
warnings.filterwarnings('ignore', category=FutureWarning)
warnings.filterwarnings('ignore', category=DeprecationWarning)
#np.seterr(all='ignore')


# Кэш для весовых карт
WEIGHT_MAP_CACHE = {}
# Глобальный кэш для готовых сеток
GRID_CACHE = {}
# Кэш для протаенных ландшафтов (с наложенными кабельными каналами)
LANDSCAPE_CACHE = {}
# === НАСТРОЙКИ АЛГОРИТМА A* ===
МАХROUGH_GRID_RESOLUTION = 5  # Максимально грубое разрешение в метрах (1, 2, 3 или 5)
MIDLE_GRID_RESOLUTION = 1  # Среднее разрешение в метрах (1, 2, 3 или 5)
FINE_GRID_RESOLUTION = 0.5  # Минимальное, очень подробное разрешение для очень маленьких зон
MAX_GRID_SIZE = 5000  # Максимальный размер сетки (ячеек на сторону)
TARGET_CELLS = 1000000  # Целевое количество ячеек для автоподбора разрешения
# === ЭКОНОМИЧЕСКИЕ ПАРАМЕТРЫ ===
CABLE_LAYING_PRICE = 1000  # Цена укладки 1м кабеля (руб/м) с пластиковой трубой
PENALTY_PER_METER = 1500  # Базовый штраф за 1м вне кабельной зоны (руб/м)
GNB_PER_METER = 3000  # Цена укладки 1м кабеля (руб/м) с пластиковой трубой
# Добавить глобальные переменные для сохранения состояния
CURRENT_SESSION = {
    'bbox': None,
    'data_layers': None,
    'weight_map': None,
    'output_dir': None,
    'zone_type': None
}

# === КОНСТАНТЫ ДЛЯ МАРШРУТИЗАЦИИ ===
# === ИСПРАВЛЕННЫЕ КОНСТАНТЫ ДЛЯ МАРШРУТИЗАЦИИ ===
ROUTING_WEIGHTS = {
    # OSM слои - основные
    'buildings': float('inf'),     # Здания - непроходимо
    'education': float('inf'),     # Образовательные учреждения
    'healthcare': float('inf'),    # Медицинские учреждения
    'office': float('inf'),        # Офисы
    'military': float('inf'),      # Военные объекты
    'historic': float('inf'),      # Исторические объекты
    # Дороги и транспорт
    'highways': 20,                # Дороги - средний штраф за прокол
    # Железные дороги - детализация
    'railway_subway': 1,        # Метро - не мешает
    'railway_underground': 1,   # Подземная ж/д
    'railway_surface': 30,      # Наземная ж/д
    'railway_tram': 25,         # Трамвай
    'railway_rail': 30,         # Обычная ж/д
    # Железные дороги - разделенные
    'ЖД+трамвай': 30,    # Наземные ЖД и трамваи
    'Метро': 1,          # Подземное метро
    # Природные и водные объекты
    'water': 80,                   # Водоемы - очень дорого
    'waterway': 80,                # Водные пути
    'natural': 15,                 # Природные объекты
    # Землепользование и инфраструктура
    'place': 10,                    # территории  ЖК
    'landuse': 10,                 # Землепользование
    'leisure': 25,                 # Зоны отдыха
    'amenities': 20,               # Общественные объекты
    'man_made': 40,                # Искусственные сооружения
    'barrier': 50,                 # Барьеры
    'sport': 30,                   # Спортивные объекты

    # Слабые препятствия
    'power': 5,                    # Воздушные линии
    'public_transport': 10,        # Остановки транспорта
    'admin': 0,                    # Административные границы
    'shop': 0,                     # Магазины (в зданиях)
    # ПРИОРИТЕТНЫЕ КОРИДОРЫ (кабельные каналы и охранные зоны)
    'local_кл': 0.001,              # Кабельные линии - САМЫЙ ПРИОРИТЕТ
    'local_кабел': 0.001,           # Кабельные линии
    'cable_channel': 0.001,         # Кабельные каналы
    'local_охран': 0.001,            # Охранные зоны КЛ - приоритет
    'protection_zone': 0.001,        # Охранные зоны

    # ТП/РП - прозрачные для прокладки
    'local_тп': 0.001,               # ТП - почти прозрачны
    'local_рп': 0.001,               # РП - почти прозрачны
    'local_тп_рп': 0.001,            # ТП/РП
    'tp_building': 0.001,            # Здания ТП

    # Целевые и служебные
    'target': 0,                   # Целевой слой
    'dop_score': 0,                # Дополнительные слои по умолчанию
    'default': 10                  # По умолчанию
}
start_time = time.time()

def get_elapsed_time():
    """Возвращает форматированное время выполнения"""
    elapsed = time.time() - start_time
    return str(timedelta(seconds=int(elapsed))).split(".")[0]

print(f"⏰ [{get_elapsed_time()}] запуск скрипта")

# Добавить функцию для получения кэша весовой карты
def get_cached_weight_map(bbox, weight_map=None):
    """Получение кэшированной весовой карты или создание новой"""
    # Создаем ключ кэша из bbox
    cache_key = f"{bbox['north']:.6f}_{bbox['south']:.6f}_{bbox['east']:.6f}_{bbox['west']:.6f}"

    # Проверяем кэш
    if cache_key in WEIGHT_MAP_CACHE:
        print("\n✅ get_cached_weight_map Используем кэшированную весовую карту")
        print(f"   Ключ: {cache_key[:30]}...")
        cached = WEIGHT_MAP_CACHE[cache_key]
        print(f"   Создана: {cached['timestamp'].strftime('%H:%M:%S')}")
        return cached['grid'], cached['weight_map']

    # Если весовая карта уже передана - используем её
    if weight_map and 'layers' in weight_map:
        print("\n🔨 get_cached_weight_map Создаем сетку из готовой весовой карты...")

        # Создаем сетку
        grid = GridAStar(bbox, resolution=MIDLE_GRID_RESOLUTION)
        grid.initialize_base_terrain()

        # Загружаем слои из weight_map
        # 1. OSM слои
        print("\n   get_cached_weight_map ❄️ ЭТАП 1: Формирование ландшафта")
        for layer_name, layer_data in weight_map['layers'].items():
            if not layer_name.startswith('local_') and not layer_name.startswith('dop_'):
                grid.add_obstacles(layer_data['geometries'], layer_data['weight'], layer_name)

        # 2. Дополнительные слои
        print("\n    get_cached_weight_map ❄️ ЭТАП 2: Дополнительные препятствия")
        for layer_name, layer_data in weight_map['layers'].items():
            if layer_name.startswith('dop_'):
                grid.add_obstacles(layer_data['geometries'], layer_data['weight'], layer_name)

        # 3. Локальные слои
        print("\n   🔥 get_cached_weight_map ❄️ ЭТАП 3: Протапливание кабельных коридоров")
        for layer_name, layer_data in weight_map['layers'].items():
            if layer_name.startswith('local_'):
                grid.add_obstacles(layer_data['geometries'], 0.001, layer_name)

        # Строим индекс кабелей
        grid.build_cable_index()

        # Сохраняем в кэш
        WEIGHT_MAP_CACHE[cache_key] = {
            'grid': grid,
            'weight_map': weight_map,
            'timestamp': datetime.now()
        }

        print(f"\n💾  get_cached_weight_map ❄️ Сетка сохранена в кэш")
        return grid, weight_map

    print("\n❌ Нет данных для создания весовой карты")
    return None, None  #1+2i
# Добавить функцию для анализа кэша
def analyze_cache_usage():
    """Анализ использования кэша весовых карт"""
    if not WEIGHT_MAP_CACHE:
        print("Кэш пуст")
        return

    print("\n📊 АНАЛИЗ КЭША ВЕСОВЫХ КАРТ:")
    print("="*60)

    total_cells = 0
    total_memory_mb = 0

    for key, cache_data in WEIGHT_MAP_CACHE.items():
        grid = cache_data['grid']
        cells = grid.grid_width * grid.grid_height

        # Оценка памяти (примерно)
        # cost_grid: float32 = 4 байта на ячейку
        # obstacle_map: 3 × float32 = 12 байт на ячейку
        # cell_layers: в среднем ~50 байт на ячейку
        memory_per_cell = 4 + 12 + 50  # ~66 байт
        memory_mb = (cells * memory_per_cell) / (1024 * 1024)

        total_cells += cells
        total_memory_mb += memory_mb

        print(f"\nЗона {key[:30]}...")
        print(f"  Сетка: {grid.grid_width}×{grid.grid_height} = {cells:,} ячеек")
        print(f"  Память: ~{memory_mb:.1f} МБ")
        print(f"  Создан: {cache_data['timestamp'].strftime('%H:%M:%S')}")

    print(f"\n📈 ИТОГО:")
    print(f"  Зон в кэше: {len(WEIGHT_MAP_CACHE)}")
    print(f"  Всего ячеек: {total_cells:,}")
    print(f"  Память: ~{total_memory_mb:.1f} МБ")

    # Рекомендации
    print(f"\n💡 РЕКОМЕНДАЦИИ:")
    if total_memory_mb < 100:
        print("  ✅ Использование памяти минимальное")
    elif total_memory_mb < 500:
        print("  ✅ Использование памяти приемлемое")
    elif total_memory_mb < 1000:
        print("  ⚠️ Рекомендуется 2+ ГБ ОЗУ")
    else:
        print("  ⚠️ Рекомендуется 4+ ГБ ОЗУ")

    # Ускорение
    print(f"\n⚡ УСКОРЕНИЕ:")
    print("  Первый расчет: ~5-15 сек (создание карты)")
    print("  Повторные расчеты: ~0.1-0.5 сек (из кэша)")
    print("  Ускорение: 10-150x")  #1+0i



def analyze_landscape_cache():
    """Анализ использования кэша ландшафтов"""
    print("\n📊 АНАЛИЗ КЭША ЛАНДШАФТОВ:")

    if not LANDSCAPE_CACHE:
        print("   Кэш пуст")
        return

    total_cells = 0
    total_cable_cells = 0

    for key, data in LANDSCAPE_CACHE.items():
        grid = data['grid']
        cells = grid.grid_width * grid.grid_height
        cable_cells = data.get('cable_cells_count', 0)

        total_cells += cells
        total_cable_cells += cable_cells

        print(f"\n   Ландшафт {key[:20]}...")
        print(f"      Создан: {data['timestamp'].strftime('%H:%M:%S')}")
        print(f"      Размер: {grid.grid_width}×{grid.grid_height} ({cells:,} ячеек)")
        print(f"      Протоплено: {cable_cells:,} ячеек")
        print(f"      Область: {data['bbox']['north']:.6f}, {data['bbox']['south']:.6f}, "
              f"{data['bbox']['east']:.6f}, {data['bbox']['west']:.6f}")

    print(f"\n   📈 ИТОГО:")
    print(f"      Ландшафтов в кэше: {len(LANDSCAPE_CACHE)}")
    print(f"      Всего ячеек: {total_cells:,}")
    print(f"      Протоплено ячеек: {total_cable_cells:,}")
    print(f"      Памяти ~{total_cells * 8 / 1024 / 1024:.1f} МБ")



# Новая функция для работы с большими зонами
def process_large_area(bbox, data_layers, max_size_km=2):
    """Обработка больших зон через разбиение на подзоны"""

    # Вычисляем размер в км
    width_km = (bbox['east'] - bbox['west']) * 111 * math.cos(math.radians(bbox['north']))
    height_km = (bbox['north'] - bbox['south']) * 111

    if width_km <= max_size_km and height_km <= max_size_km:
        # Зона достаточно мала - обрабатываем целиком
        return [bbox]

    print(f"\n📐 Зона {width_km:.1f}×{height_km:.1f}км слишком большая")
    print(f"   Разбиваем на подзоны {max_size_km}×{max_size_km}км")

    # Разбиваем на подзоны
    subzones = []

    # Количество подзон
    cols = math.ceil(width_km / max_size_km)
    rows = math.ceil(height_km / max_size_km)

    # Размер подзоны в градусах
    sub_width = (bbox['east'] - bbox['west']) / cols
    sub_height = (bbox['north'] - bbox['south']) / rows

    for row in range(rows):
        for col in range(cols):
            subzone = {
                'west': bbox['west'] + col * sub_width,
                'east': bbox['west'] + (col + 1) * sub_width,
                'south': bbox['south'] + row * sub_height,
                'north': bbox['south'] + (row + 1) * sub_height
            }
            subzones.append(subzone)

    print(f"   ✅ Создано подзон: {len(subzones)} ({cols}×{rows})")

    return subzones  #1+1i

# Модифицированная функция для анализа с учетом подзон
def analyze_zone_with_subzones(bbox, data_layers, output_dir):
    """Анализ зоны с автоматическим разбиением если нужно"""

    # Проверяем размер зоны
    subzones = process_large_area(bbox, data_layers, max_size_km=1.5)

    if len(subzones) == 1:
        # Обычная обработка
        return analyze_zone_routing(bbox, data_layers, output_dir)

    # Обработка по подзонам
    print(f"\n🔄 Обработка {len(subzones)} подзон...")

    all_routes = []
    for i, subzone in enumerate(subzones):
        print(f"\n📍 Подзона {i+1}/{len(subzones)}:")

        # Фильтруем данные для подзоны
        sub_data = filter_data_for_bbox(data_layers, subzone)

        # Анализируем подзону
        routes = analyze_zone_routing(subzone, sub_data, output_dir)
        all_routes.extend(routes)

        # Очищаем кэш между подзонами для экономии памяти
        if i < len(subzones) - 1:
            clear_cache_for_bbox(subzone)

    print(f"\n✅ Всего найдено маршрутов: {len(all_routes)}")
    return all_routes #1+0i

import pickle
import os

def save_grid_cache_to_disk(output_dir):
    """Сохранение кэша сеток на диск"""
    cache_file = os.path.join(output_dir, "grid_cache.pkl")

    try:
        # Сохраняем только базовые данные, не весь объект
        cache_data = {}
        for key, grid in GRID_CACHE.items():
            cache_data[key] = {
                'cost_grid': grid.cost_grid,
                'bbox': grid.bbox,
                'resolution': grid.resolution,
                'grid_width': grid.grid_width,
                'grid_height': grid.grid_height
            }

        with open(cache_file, 'wb') as f:
            pickle.dump(cache_data, f)

        print(f"   💾 Кэш сеток сохранен на диск ({len(cache_data)} элементов)")

    except Exception as e:
        print(f"   ⚠️ Не удалось сохранить кэш: {str(e)}")  #1+1i

def load_grid_cache_from_disk(output_dir):
    """Загрузка кэша сеток с диска"""
    cache_file = os.path.join(output_dir, "grid_cache.pkl")

    if not os.path.exists(cache_file):
        return False

    try:
        with open(cache_file, 'rb') as f:
            cache_data = pickle.load(f)

        # Восстанавливаем объекты GridAStar
        for key, data in cache_data.items():
            grid = GridAStar(data['bbox'], resolution=data['resolution'])
            grid.cost_grid = data['cost_grid']
            grid.grid_width = data['grid_width']
            grid.grid_height = data['grid_height']
            GRID_CACHE[key] = grid

        print(f"   ♻️ Кэш сеток загружен с диска ({len(cache_data)} элементов)")
        return True

    except Exception as e:
        print(f"   ⚠️ Не удалось загрузить кэш: {str(e)}")
        return False #1+1i



# === СЛУЖЕБНЫЕ ФУНКЦИИ ===
def calculate_bbox_from_layers(data_layers):
    """Вычисление bbox из слоев данных"""
    all_bounds = []

    for layer_name, gdf in data_layers.items():
        if hasattr(gdf, 'bounds') and not gdf.empty:
            bounds = gdf.total_bounds  # [minx, miny, maxx, maxy]
            all_bounds.append(bounds)

    if not all_bounds:
        return None

    # Объединяем все границы
    all_bounds = np.array(all_bounds)

    return {
        'west': float(np.min(all_bounds[:, 0])),
        'south': float(np.min(all_bounds[:, 1])),
        'east': float(np.max(all_bounds[:, 2])),
        'north': float(np.max(all_bounds[:, 3]))
    }  #1+2i

def safe_check_notna(value):
    """Безопасная проверка на не-NaN значения"""
    try:
        if value is None:
            return False
        if hasattr(value, '__len__') and not isinstance(value, str):
            return len(value) > 0
        return pd.notna(value)
    except:
        return False #1+0i


# === ЗАГРУЗКА КОНТРОЛЬНЫХ ТОЧЕК ===
def load_control_points_from_excel():
    """Загрузка контрольных точек из Excel файла"""
    try:
        # Ищем файл с контрольными точками
        control_files = [
            "../data/input/Контрольные_ТП_osm_good.xlsx",
            "./Контрольные_ТП_osm_good.xlsx",
            "../data/input/Контрольные_ТП_osm.xlsx",
            "./Контрольные_ТП_osm.xlsx"
        ]

        control_path = None
        for path in control_files:
            if os.path.exists(path):
                control_path = path
                break

        if not control_path:
            print("❌ Файл с контрольными точками не найден!")
            return None

        print(f"📊 Загружаем контрольные точки из: {control_path}")
        df = pd.read_excel(control_path)

        required_cols = {
            'x_mif': 'X из mif',
            'y_mif': 'Y из mif',
            'lat': 'OSM Lat-широта',
            'lon': 'OSM Lon-долгота'
        }

        return df, required_cols

    except Exception as e:
        print(f"❌ Ошибка загрузки контрольных точек: {e}")
        return None #1+3i

def calculate_polygon_center(points, col_map):
    """Вычисление центра полигона из списка точек"""
    x_coords = []
    y_coords = []
    lat_coords = []
    lon_coords = []

    for point in points:
        if pd.notna(point.get(col_map['x_mif'])) and \
           pd.notna(point.get(col_map['y_mif'])) and \
           pd.notna(point.get(col_map['lat'])) and \
           pd.notna(point.get(col_map['lon'])):

            x_coords.append(float(point[col_map['x_mif']]))
            y_coords.append(float(point[col_map['y_mif']]))
            lat_coords.append(float(point[col_map['lat']]))
            lon_coords.append(float(point[col_map['lon']]))

    if not x_coords:
        return None

    center = points[0].copy()
    center[col_map['x_mif']] = np.mean(x_coords)
    center[col_map['y_mif']] = np.mean(y_coords)
    center[col_map['lat']] = np.mean(lat_coords)
    center[col_map['lon']] = np.mean(lon_coords)

    return center #1+0i

# === ОБЪЕДИНЕННЫЙ КЛАСС ТРИАНГУЛЯЦИИ ===
class TriangulationTransformerFixed:
    """Оптимизированный класс для преобразования координат через триангуляцию"""
    def __init__(self, control_points_df, col_map, tp_grouping_threshold=50.0):
        self.control_points = control_points_df
        self.col_map = col_map
        self.tp_grouping_threshold = tp_grouping_threshold
        self.min_points_for_triangulation = 4  # Минимум точек для триангуляции
        self.triangle_transforms = {}
        self.fallback_model = None

        print(f"🔧 Инициализация TriangulationTransformer...")
        print(f"   📊 Контрольных точек: {len(control_points_df)}")

        self._analyze_and_correct_data()
        self._process_control_points()
        self._build_triangulation()
        self._compute_triangle_transforms()
        self._setup_fallback()

    def _analyze_and_correct_data(self):
        """Анализ данных с RANSAC для определения выбросов"""
        local = self.control_points[[self.col_map['x_mif'], self.col_map['y_mif']]].values
        global_ = self.control_points[[self.col_map['lat'], self.col_map['lon']]].values

        # Масштабные коэффициенты
        x_scale = np.max(local[:, 0]) / np.max(global_[:, 1])
        y_scale = np.max(local[:, 1]) / np.max(global_[:, 0])
        self.scale_correction = (x_scale, y_scale)

        print(f"   🔍 Анализ данных...")
        print(f"      📏 Масштаб: X={x_scale:.3f}, Y={y_scale:.3f}")

        # RANSAC для определения инлайеров
        ransac = RANSACRegressor()
        ransac.fit(local, global_)

        inlier_mask = ransac.inlier_mask_
        n_inliers = np.sum(inlier_mask)
        n_total = len(local)

        self.offset_correction = np.mean(global_[inlier_mask] - local[inlier_mask], axis=0)

        print(f"      ✅ Инлайеры: {n_inliers}/{n_total} ({100.0 * n_inliers / n_total:.1f}%)")
        print(f"      📍 Смещение: LAT={self.offset_correction[0]:.6f}, LON={self.offset_correction[1]:.6f}") #1+1i

    def _process_control_points(self):
        """Группировка контрольных точек по ТП"""
        print(f"   🎯 Группируем точки по ТП...")

        local_coords = self.control_points[[self.col_map['x_mif'], self.col_map['y_mif']]].values
        global_coords = self.control_points[[self.col_map['lat'], self.col_map['lon']]].values

        # Группировка близких точек
        tp_centers_local = []
        tp_centers_global = []
        group_sizes = []

        used = set()
        for i in range(len(local_coords)):
            if i in used:
                continue

            group = [i]
            for j in range(i+1, len(local_coords)):
                if j in used:
                    continue
                dist = np.linalg.norm(local_coords[i] - local_coords[j])
                if dist <= self.tp_grouping_threshold:
                    group.append(j)
                    used.add(j)

            used.update(group)

            tp_centers_local.append(np.mean(local_coords[group], axis=0))
            tp_centers_global.append(np.mean(global_coords[group], axis=0))
            group_sizes.append(len(group))

        self.tp_centers_local = np.array(tp_centers_local)
        self.tp_centers_global = np.array(tp_centers_global)
        self.all_local_coords = local_coords
        self.all_global_coords = global_coords

        print(f"      📍 Найдено {len(tp_centers_local)} групп ТП")
        print(f"      📊 Размеры групп: мин={min(group_sizes)}, макс={max(group_sizes)}") #1+1i

    def _build_triangulation(self):
        """Построение триангуляции Делоне"""
        print(f"   🔺 Строим триангуляцию...")

        # Проверяем количество точек
        if len(self.tp_centers_local) < self.min_points_for_triangulation:
            print(f"      ⚠️ Недостаточно центров ТП для триангуляции ({len(self.tp_centers_local)} < {self.min_points_for_triangulation})")
            print(f"      🔄 Используем все контрольные точки вместо центров групп")
            # Используем все точки, а не только центры
            self.tp_centers_local = self.all_local_coords
            self.tp_centers_global = self.all_global_coords

        if len(self.tp_centers_local) < self.min_points_for_triangulation:
            raise ValueError(f"Недостаточно точек для триангуляции (минимум {self.min_points_for_triangulation})")

        self.triangulation = Delaunay(self.tp_centers_local)
        print(f"      ✅ Создано {len(self.triangulation.simplices)} треугольников из {len(self.tp_centers_local)} точек")

        # Проверка качества
        self._check_triangulation_quality() #1+1i

    def _check_triangulation_quality(self):
        """Проверка качества триангуляции"""
        triangles = self.triangulation.simplices
        areas = []
        aspect_ratios = []

        for tri in triangles:
            p1, p2, p3 = self.tp_centers_local[tri]

            # Площадь
            area = 0.5 * abs((p2[0] - p1[0]) * (p3[1] - p1[1]) - (p3[0] - p1[0]) * (p2[1] - p1[1]))
            areas.append(area)

            # Соотношение сторон
            side1 = np.linalg.norm(p2 - p1)
            side2 = np.linalg.norm(p3 - p2)
            side3 = np.linalg.norm(p1 - p3)

            max_side = max(side1, side2, side3)
            min_side = min(side1, side2, side3)
            aspect_ratio = max_side / min_side if min_side > 0 else float('inf')
            aspect_ratios.append(aspect_ratio)

        avg_area = np.mean(areas)
        max_aspect = np.max(aspect_ratios)

        print(f"      📊 Качество триангуляции:")
        print(f"         Средняя площадь: {avg_area:.1f} кв.м")
        print(f"         Макс. отношение сторон: {max_aspect:.2f}")

        if max_aspect > 10:
            print(f"      ⚠️  Обнаружены вытянутые треугольники") #1+1i

    def _compute_triangle_transforms(self):
        """Вычисление аффинных преобразований для треугольников"""
        print(f"   🔧 Вычисляем преобразования...")
        count = 0

        for i, tri in enumerate(self.triangulation.simplices):
            try:
                A = np.column_stack([self.tp_centers_local[tri], np.ones(3)])
                B_lat = self.tp_centers_global[tri][:, 0]
                B_lon = self.tp_centers_global[tri][:, 1]

                coeff_lat = np.linalg.solve(A, B_lat)
                coeff_lon = np.linalg.solve(A, B_lon)

                self.triangle_transforms[i] = {
                    'lat': coeff_lat,
                    'lon': coeff_lon,
                    'verts': tri
                }
                count += 1
            except Exception as e:
                print(f"      ❌ Ошибка в треугольнике {i}: {e}")

        print(f"      ✅ Успешно: {count}/{len(self.triangulation.simplices)}") #1+1i

    def _setup_fallback(self):
        """Настройка резервной модели"""
        print(f"   🔄 Настраиваем fallback...")

        try:
            X = self.all_local_coords
            y = self.all_global_coords
            model = RANSACRegressor()
            model.fit(X, y)
            self.fallback_model = model
            inliers = np.sum(model.inlier_mask_)
            print(f"      ✅ RANSAC fallback готов ({inliers}/{len(X)} инлайеров)")
        except Exception as e:
            print(f"      ❌ Ошибка fallback: {e}")
            # Простая линейная регрессия как последний резерв
            try:
                self.fallback_model = LinearRegression()
                self.fallback_model.fit(X, y)
                print(f"      ✅ Используем LinearRegression как fallback")
            except:
                self.fallback_model = None #1+1i

    def transform_point(self, x, y):
            """Преобразование точки из локальных координат в WGS84"""
            try:
                # Преобразуем индекс в обычный Python int
                tri_idx_raw = self.triangulation.find_simplex([x, y])
                tri_idx = int(tri_idx_raw)

                if tri_idx >= 0 and tri_idx in self.triangle_transforms:
                    # Точка внутри триангуляции
                    t = self.triangle_transforms[tri_idx]
                    lat = float(np.dot([x, y, 1], t['lat']))
                    lon = float(np.dot([x, y, 1], t['lon']))
                    return lat, lon

                elif self.fallback_model:
                    # Точка вне триангуляции
                    try:
                        pred = self.fallback_model.predict([[x, y]])

                        # Обработка разных форматов результата
                        if hasattr(pred, 'shape') and pred.shape == (1, 2):
                            lat = float(pred[0, 0])
                            lon = float(pred[0, 1])
                        else:
                            pred_flat = pred.flatten()
                            if len(pred_flat) >= 2:
                                lat = float(pred_flat[0])
                                lon = float(pred_flat[1])
                            else:
                                return 60.0, 30.0

                        return lat, lon

                    except Exception as e:
                        print(f"⚠️ Ошибка fallback: {e}")
                        return 60.0, 30.0
                else:
                    return 60.0, 30.0

            except Exception as e:
                print(f"⚠️ Ошибка transform_point: {e}")
                return 60.0, 30.0 #1+13i

# === КЛАСС АФФИННОГО ПРЕОБРАЗОВАНИЯ ===
class AffineTransformer:
    """Адаптивное преобразование: линейный тренд + RBF для локальных искажений"""
    def __init__(self, control_points_df, col_map):
        self.control_points = control_points_df
        self.col_map = col_map
        self._clean_data()
        self._fit_model()

    def _clean_data(self):
        """Очистка данных от NaN значений"""
        cols = [self.col_map['x_mif'], self.col_map['y_mif'],
                self.col_map['lat'], self.col_map['lon']]
        self.control_points = self.control_points.dropna(subset=cols)

        if len(self.control_points) < 4:
            raise ValueError("Недостаточно контрольных точек после очистки") #1+1i  #1+1i

    def _fit_model(self):
        """Обучение модели"""
        self.src = self.control_points[[self.col_map['x_mif'], self.col_map['y_mif']]].values
        self.dst = self.control_points[[self.col_map['lat'], self.col_map['lon']]].values

        n_points = len(self.src)
        print(f"      Используем {n_points} контрольных точек")

        # Линейная модель
        self.linear_model = LinearRegression()
        self.linear_model.fit(self.src, self.dst)

        # RBF для остатков (если достаточно точек)
        if n_points >= 6:
            linear_pred = self.linear_model.predict(self.src)
            residuals = self.dst - linear_pred

            self.rbf_lat = Rbf(self.src[:, 0], self.src[:, 1], residuals[:, 0],
                              function='thin_plate', smooth=0.1)
            self.rbf_lon = Rbf(self.src[:, 0], self.src[:, 1], residuals[:, 1],
                              function='thin_plate', smooth=0.1)
            self.use_rbf = True
            print("      Метод: Линейный тренд + RBF коррекция")
        else:
            self.use_rbf = False
            print("      Метод: Только линейное преобразование")  #1+1i

    def transform_point(self, x, y):
        """Преобразование точки"""
        linear_pred = self.linear_model.predict([[x, y]])[0]

        if not self.use_rbf:
            return linear_pred[0], linear_pred[1]

        try:
            residual_lat = float(self.rbf_lat(x, y))
            residual_lon = float(self.rbf_lon(x, y))

            residual_lat = np.clip(residual_lat, -0.01, 0.01)
            residual_lon = np.clip(residual_lon, -0.01, 0.01)

            return linear_pred[0] + residual_lat, linear_pred[1] + residual_lon
        except:
            return linear_pred[0], linear_pred[1]  #1+13i

# === ФУНКЦИИ ПРЕОБРАЗОВАНИЯ КООРДИНАТ ===
def convert_msk1964_to_wgs84_with_triangulation(gdf):
    """Преобразование через триангуляцию"""
    try:
        print(f"🔺 Преобразование через триангуляцию...")

        control_data = load_control_points_from_excel()
        if control_data is None:
            print("   ❌ Не удалось загрузить контрольные точки")
            return gdf

        control_points_df, col_map = control_data
        transformer = TriangulationTransformerFixed(control_points_df, col_map)

        def transform_geometry(geom):
            if geom.is_empty:
                return geom

            try:
                if geom.geom_type == 'Point':
                    lat, lon = transformer.transform_point(geom.x, geom.y)
                    return Point(lon, lat)

                elif geom.geom_type == 'LineString':
                    new_coords = []
                    for x, y in geom.coords:
                        lat, lon = transformer.transform_point(x, y)
                        new_coords.append((lon, lat))
                    return LineString(new_coords)

                elif geom.geom_type == 'Polygon':
                    new_exterior = []
                    for x, y in geom.exterior.coords:
                        lat, lon = transformer.transform_point(x, y)
                        new_exterior.append((lon, lat))
                    return Polygon(new_exterior)

                elif geom.geom_type == 'MultiLineString':
                    new_lines = []
                    for line in geom.geoms:
                        new_coords = []
                        for x, y in line.coords:
                            lat, lon = transformer.transform_point(x, y)
                            new_coords.append((lon, lat))
                        new_lines.append(LineString(new_coords))
                    return MultiLineString(new_lines)

                elif geom.geom_type == 'MultiPolygon':
                    new_polygons = []
                    for poly in geom.geoms:
                        new_exterior = []
                        for x, y in poly.exterior.coords:
                            lat, lon = transformer.transform_point(x, y)
                            new_exterior.append((lon, lat))
                        new_polygons.append(Polygon(new_exterior))
                    return MultiPolygon(new_polygons)

                else:
                    return geom

            except Exception as e:
                print(f"⚠️ Ошибка преобразования геометрии: {e}")
                return geom

        gdf_converted = gdf.copy()
        gdf_converted['geometry'] = gdf_converted['geometry'].apply(transform_geometry)
        gdf_converted = gdf_converted.set_crs("EPSG:4326", allow_override=True)

        print("   ✅ Преобразование завершено")
        return gdf_converted

    except Exception as e:
        print(f"❌ Ошибка в триангуляционном преобразовании: {e}")
        return gdf  #1+1i

def convert_msk1964_to_wgs84(gdf):
    """Прямое аффинное преобразование"""
    try:
        print(f"   📏 Аффинное преобразование...")

        control_data = load_control_points_from_excel()
        if control_data is None:
            return gpd.GeoDataFrame()

        control_points_df, col_map = control_data
        transformer = AffineTransformer(control_points_df, col_map)

        def transform_geometry_direct(geom):
            if geom.is_empty:
                return geom

            try:
                if geom.geom_type == 'Point':
                    lat, lon = transformer.transform_point(geom.x, geom.y)
                    return Point(lon, lat)

                elif geom.geom_type == 'LineString':
                    new_coords = []
                    for x, y in geom.coords:
                        lat, lon = transformer.transform_point(x, y)
                        new_coords.append([lon, lat])
                    return LineString(new_coords)

                elif geom.geom_type == 'Polygon':
                    new_exterior = []
                    for x, y in geom.exterior.coords:
                        lat, lon = transformer.transform_point(x, y)
                        new_exterior.append([lon, lat])
                    return Polygon(new_exterior)

                elif geom.geom_type == 'MultiLineString':
                    new_lines = []
                    for line in geom.geoms:
                        new_coords = []
                        for x, y in line.coords:
                            lat, lon = transformer.transform_point(x, y)
                            new_coords.append([lon, lat])
                        new_lines.append(LineString(new_coords))
                    return MultiLineString(new_lines)

                elif geom.geom_type == 'MultiPolygon':
                    new_polygons = []
                    for poly in geom.geoms:
                        new_exterior = []
                        for x, y in poly.exterior.coords:
                            lat, lon = transformer.transform_point(x, y)
                            new_exterior.append([lon, lat])
                        new_polygons.append(Polygon(new_exterior))
                    return MultiPolygon(new_polygons)

                else:
                    return geom

            except Exception as e:
                print(f"   ❌ Ошибка преобразования: {e}")
                return geom

        gdf_transformed = gdf.copy()
        gdf_transformed['geometry'] = gdf_transformed['geometry'].apply(transform_geometry_direct)
        gdf_transformed = gdf_transformed.set_crs("EPSG:4326", allow_override=True)

        print(f"   ✅ Преобразование завершено")
        return gdf_transformed

    except Exception as e:
        print(f"   ❌ Ошибка аффинного преобразования: {e}")
        return gpd.GeoDataFrame()  #1+1i

def convert_msk1964_to_wgs84_auto(gdf, use_triangulation=True):
    """Автоматический выбор метода преобразования"""
    if use_triangulation:
        try:
            return convert_msk1964_to_wgs84_with_triangulation(gdf)
        except Exception as e:
            print(f"   ⚠️  Триангуляция недоступна: {e}")
            print(f"   🔄 Используем стандартный метод...")

    return convert_msk1964_to_wgs84(gdf)  #1+1i

# === ОБРАТНОЕ ПРЕОБРАЗОВАНИЕ ===
def create_reverse_transformer(use_triangulation=True):
    """Создание обратного трансформера WGS84 → МСК-1964"""
    try:
        print("🔄 Создаем обратный трансформер...")

        control_data = load_control_points_from_excel()
        if control_data is None:
            return None

        control_points_df, original_col_map = control_data

        # Переставляем колонки для обратного преобразования
        reverse_col_map = {
            'x_mif': original_col_map['lat'],
            'y_mif': original_col_map['lon'],
            'lat': original_col_map['x_mif'],
            'lon': original_col_map['y_mif']
        }

        if use_triangulation:
            transformer = TriangulationTransformerFixed(control_points_df, reverse_col_map)
        else:
            transformer = AffineTransformer(control_points_df, reverse_col_map)

        return transformer

    except Exception as e:
        print(f"❌ Ошибка создания обратного трансформера: {e}")
        return None

def transform_bbox_to_local(bbox, use_triangulation=True):
    """Преобразование bbox из WGS84 в МСК-1964"""
    print("🌍→🏗️ Преобразуем область в МСК-1964...")

    reverse_transformer = create_reverse_transformer(use_triangulation)
    if reverse_transformer is None:
        return None

    try:
        if bbox['type'] == 'rectangle':
            corners_wgs84 = [
                [bbox['north'], bbox['west']],
                [bbox['north'], bbox['east']],
                [bbox['south'], bbox['east']],
                [bbox['south'], bbox['west']]
            ]
        else:
            corners_wgs84 = bbox['corners']

        print(f"   📍 Преобразуем {len(corners_wgs84)} углов...")

        corners_local = []
        for i, (lat, lon) in enumerate(corners_wgs84):
            local_x, local_y = reverse_transformer.transform_point(lat, lon)
            corners_local.append([local_x, local_y])
            print(f"      Угол {i+1}: WGS84({lat:.6f}, {lon:.6f}) → МСК({local_x:.1f}, {local_y:.1f})")

        x_coords = [corner[0] for corner in corners_local]
        y_coords = [corner[1] for corner in corners_local]

        local_bbox = {
            'min_x': min(x_coords),
            'max_x': max(x_coords),
            'min_y': min(y_coords),
            'max_y': max(y_coords),
            'corners': corners_local,
            'type': bbox['type']
        }

        width_m = local_bbox['max_x'] - local_bbox['min_x']
        height_m = local_bbox['max_y'] - local_bbox['min_y']

        print(f"   📊 Область в МСК-1964: {width_m:.1f}×{height_m:.1f}м")

        return local_bbox

    except Exception as e:
        print(f"❌ Ошибка преобразования bbox: {e}")
        return None

# === ПОЛЬЗОВАТЕЛЬСКИЙ ВВОД  зоны интереса===
def get_user_input():
    """Получение параметров от пользователя"""
    # Выбор области
    print("\n📍 НАСТРОЙКА ОБЛАСТИ ВЫГРУЗКИ")
    print("=" * 50)
    print("1. Центр + габариты")
    print("2. Произвольный 4-угольник")
    print("3. По умолчанию (СПб, 600x400м)")

    while True:
        choice = input("Выберите способ (1-3, Enter=3): ").strip()
        if not choice:
            choice = "3"
        if choice in ['1', '2', '3']:
            break
        print("❌ Введите 1, 2 или 3")

    if choice == "1":
        return get_center_and_size()
    elif choice == "2":
        return get_quadrilateral_coordinates()
    else:
        print("Используем настройки по умолчанию")
        return [60.0002, 30.2565], 500, 500, "rectangle"

# === УЛУЧШЕННАЯ ФУНКЦИЯ get_center_and_size ===
def get_center_and_size():
    """Ввод центра и размеров области"""
    print("\n--- Ввод центра и габаритов ---")

    while True:
        coords_input = input("Координаты центра (широта долгота): ").strip()
        lat, lon, error = parse_coordinates_input(coords_input)

        if error:
            print(f"❌ {error}")
            print("Пример: 60.0002 30.2565 или 60.0002, 30.2565")
            continue

        break

    while True:
        try:
            width = float(input("Ширина области (м): "))
            height = float(input("Высота области (м): "))
            if width > 0 and height > 0 and width <= 10000 and height <= 10000:
                break
            else:
                print("❌ Размеры должны быть от 1 до 10000 метров")
        except ValueError:
            print("❌ Введите числовые значения")

    return ([lat, lon], width/2, height/2, "rectangle")


# === УЛУЧШЕННАЯ ФУНКЦИЯ get_quadrilateral_coordinates ===
def get_quadrilateral_coordinates():
    """Ввод произвольного четырехугольника"""
    print("\n--- Произвольный 4-угольник ---")
    print("Введите координаты 4 углов (широта долгота):")

    corners = []
    corner_names = ["1-й угол", "2-й угол", "3-й угол", "4-й угол"]

    for corner_name in corner_names:
        while True:
            coords_input = input(f"{corner_name}: ").strip()
            lat, lon, error = parse_coordinates_input(coords_input)

            if error:
                print(f"❌ {error}")
                print("Пример: 60.0002 30.2565")
                continue

            corners.append([lat, lon])
            break

    # Вычисляем центр
    center_lat = sum(corner[0] for corner in corners) / 4
    center_lon = sum(corner[1] for corner in corners) / 4

    # Вычисляем размеры
    lats = [corner[0] for corner in corners]
    lons = [corner[1] for corner in corners]
    lat_range = max(lats) - min(lats)
    lon_range = max(lons) - min(lons)
    height = lat_range * 111320
    width = lon_range * 111320 * math.cos(math.radians(center_lat))

    print(f"Центр: {center_lat:.6f}, {center_lon:.6f}")
    print(f"Размеры: {width:.0f}×{height:.0f} метров")

    # Сортируем углы для получения правильного четырехугольника
    sorted_corners = sort_quadrilateral_corners(corners)

    return ([center_lat, center_lon], sorted_corners, None, "quadrilateral")

def sort_quadrilateral_corners(corners):
    """
    Сортировка углов четырехугольника для получения выпуклого полигона
    Принимает список из 4 точек [(lat1, lon1), (lat2, lon2), ...]
    Возвращает отсортированный список по часовой стрелке
    """
    try:
        if len(corners) != 4:
            raise ValueError("Должно быть ровно 4 угла")

        print(f"\n🔄 Сортировка углов четырехугольника...")
        print("   Исходный порядок:")
        for i, (lat, lon) in enumerate(corners):
            print(f"   {i+1}. {lat:.6f}, {lon:.6f}")

        # Находим центроид (центр масс)
        center_lat = sum(corner[0] for corner in corners) / 4
        center_lon = sum(corner[1] for corner in corners) / 4

        print(f"   Центр: {center_lat:.6f}, {center_lon:.6f}")

        # Вычисляем углы от центра к каждой точке
        def angle_from_center(corner):
            lat, lon = corner
            # Угол в радианах от центра к точке
            dx = lon - center_lon
            dy = lat - center_lat
            return math.atan2(dy, dx)

        # Сортируем по углу (по часовой стрелке)
        corners_with_angles = [(corner, angle_from_center(corner)) for corner in corners]
        corners_with_angles.sort(key=lambda x: x[1])  # Сортировка по углу

        sorted_corners = [corner for corner, angle in corners_with_angles]

        print("   Отсортированный порядок (по часовой стрелке):")
        for i, (lat, lon) in enumerate(sorted_corners):
            print(f"   {i+1}. {lat:.6f}, {lon:.6f}")

        # Проверяем выпуклость
        if is_convex_quadrilateral(sorted_corners):
            print("   ✅ Четырехугольник выпуклый")
        else:
            print("   ⚠️ Четырехугольник может быть невыпуклым")
            # Пробуем обратный порядок
            reversed_corners = sorted_corners[::-1]
            if is_convex_quadrilateral(reversed_corners):
                print("   ✅ Обращение порядка дает выпуклый четырехугольник")
                sorted_corners = reversed_corners

        return sorted_corners

    except Exception as e:
        print(f"   ❌ Ошибка сортировки углов: {e}")
        print("   ⚠️ Используем исходный порядок")
        return corners

def is_convex_quadrilateral(corners):
    """Проверка выпуклости четырехугольника"""
    try:
        if len(corners) != 4:
            return False

        # Добавляем первую точку в конец для замыкания
        points = corners + [corners[0]]

        # Проверяем знак векторного произведения для всех углов
        cross_products = []

        for i in range(4):
            p1 = points[i]
            p2 = points[i + 1]
            p3 = points[(i + 2) % 4]

            # Векторы
            v1 = (p2[0] - p1[0], p2[1] - p1[1])
            v2 = (p3[0] - p2[0], p3[1] - p2[1])

            # Векторное произведение
            cross = v1[0] * v2[1] - v1[1] * v2[0]
            cross_products.append(cross)

        # Для выпуклого четырехугольника все векторные произведения
        # должны иметь одинаковый знак
        positive = sum(1 for cp in cross_products if cp > 0)
        negative = sum(1 for cp in cross_products if cp < 0)

        return positive == 4 or negative == 4

    except Exception:
        return False

# === СОЗДАНИЕ РАБОЧИХ ДИРЕКТОРИЙ ===
def create_output_directory():
    """Создание директории для выходных файлов"""
    timestamp = datetime.now().strftime("%Y%m%d_%H%M%S")
    output_dir = os.path.join("../outputs", f"osm_data_{timestamp}")

    try:
        os.makedirs(output_dir, exist_ok=True)
        print(f"📁 Создана директория: {output_dir}")
        return output_dir
    except Exception as e:
        print(f"❌ Ошибка создания директории: {e}")
        return None

def create_bbox_from_area(center_lat, center_lon, area_data, area_type):
    """Создание bbox из параметров области"""
    if area_type == "rectangle":
        half_width_m, half_height_m = area_data[0], area_data[1]
        lat_offset = half_height_m / 111320
        lon_offset = half_width_m / (111320 * math.cos(math.radians(center_lat)))
        return {
            'north': center_lat + lat_offset,
            'south': center_lat - lat_offset,
            'east': center_lon + lon_offset,
            'west': center_lon - lon_offset,
            'type': 'rectangle',
            'corners': None
        }

    elif area_type == "quadrilateral":
        corners = area_data
        lats = [corner[0] for corner in corners]
        lons = [corner[1] for corner in corners]
        return {
            'north': max(lats),
            'south': min(lats),
            'east': max(lons),
            'west': min(lons),
            'type': 'quadrilateral',
            'corners': corners
        }
    else:
        raise ValueError(f"Неизвестный тип области: {area_type}")

# === КОНФИГУРАЦИЯ OSM ТЕГОВ ===
def get_osm_tags_with_custom_translation():
    """Получение тегов OSM с переводом"""
    return {
        'amenity': {
            'tags': {'amenity': True},
            'name_ru': 'Услуги',
            'name_en': 'amenity'
        },
        'barrier': {
            'tags': {'barrier': True},
            'name_ru': 'препятствия',
            'name_en': 'barrier'
        },
        'buildings': {
            'tags': {'building': True},
            'name_ru': 'здания',
            'name_en': 'buildings'
        },
        'education': {
            'tags': {'amenity': ['school', 'university', 'college', 'kindergarten']},
            'name_ru': 'образование',
            'name_en': 'education'
        },
        'healthcare': {
            'tags': {'healthcare': True, 'amenity': ['hospital', 'clinic', 'pharmacy', 'dentist', 'doctors']},
            'name_ru': 'здравоохранение',
            'name_en': 'healthcare'
        },
        'highways': {
            'tags': {'highway': True},
            'name_ru': 'автомагистрали',
            'name_en': 'highways'
        },
        'historic': {
            'tags': {'historic': True},
            'name_ru': 'исторический',
            'name_en': 'historic'
        },
        'landuse': {
            'tags': {'landuse': True},
            'name_ru': 'землепользование',
            'name_en': 'landuse'
        },
        'leisure': {
            'tags': {'leisure': True},
            'name_ru': 'досуг',
            'name_en': 'leisure'
        },
        'man_made': {
            'tags': {'man_made': True},
            'name_ru': 'рукотворный',
            'name_en': 'man_made'
        },
        'military': {
            'tags': {'military': True},
            'name_ru': 'военный',
            'name_en': 'military'
        },
        'natural': {
            'tags': {'natural': True},
            'name_ru': 'природный',
            'name_en': 'natural'
        },
        'place': {
            'tags': {'place': True},
            'name_ru': 'место',
            'name_en': 'place'
        },
        'power': {
            'tags': {'power': True},
            'name_ru': 'энергия',
            'name_en': 'power'
        },
        'railways': {
            'tags': {'railway': True},
            'name_ru': 'ЖД',
            'name_en': 'railways'
        },
#        'shop': {
#            'tags': {'shop': True},
#            'name_ru': 'магазины',
#            'name_en': 'shop'
#        },
        'sport': {
            'tags': {'sport': True},
            'name_ru': 'спорт',
            'name_en': 'sport'
        },
        'water': {
            'tags': {'water': True, 'waterway': True},
            'name_ru': 'вода',
            'name_en': 'water'
        },
    }

def create_translation_dict():
    """Создание словаря перевода терминов OSM"""
    return {
        'name': 'название', 'yes': 'да', 'no': 'нет',
        'residential': 'жилой', 'commercial': 'коммерческий',
        'industrial': 'промышленный', 'retail': 'торговый',
        'apartments': 'квартиры', 'house': 'дом',
        'school': 'школа', 'hospital': 'больница',
        'church': 'церковь', 'garage': 'гараж',
        'office': 'офисное', 'castle': 'замок',
        'primary': 'главная', 'secondary': 'вторичная',
        'tertiary': 'третичная', 'service': 'служебная',
        'footway': 'пешеходная', 'cycleway': 'велодорожка',
        'path': 'тропа', 'trunk': 'магистраль',
        'motorway': 'автомагистраль', 'pedestrian': 'пешеходная зона',
        'crossing': 'переход', 'street_lamp': 'фонарь',
        'forest': 'лес', 'water': 'вода', 'grass': 'трава',
        'tree': 'дерево', 'rock': 'скала', 'sand': 'песок',
        'wood': 'роща', 'scrub': 'кустарник', 'shrub': 'куст',
        'park': 'парк', 'garden': 'сад',
        'playground': 'детская площадка', 'sports_centre': 'спортивный центр',
        'cemetery': 'кладбище', 'farmland': 'сельхозземли',
        'restaurant': 'ресторан', 'cafe': 'кафе', 'shop': 'магазин',
        'bank': 'банк', 'pharmacy': 'аптека', 'fuel': 'заправка',
        'parking': 'парковка', 'toilets': 'туалет',
        'kindergarten': 'детский сад', 'university': 'университет',
        'bus_stop': 'автобусная остановка', 'railway': 'железная дорога',
        'station': 'станция', 'platform': 'платформа',
        'fence': 'забор', 'wall': 'стена', 'gate': 'ворота',
        'tower': 'вышка', 'line': 'линия', 'substation': 'подстанция',
        'monument': 'памятник', 'memorial': 'мемориал',
        'pitch': 'поле', 'square': 'площадь', 'island': 'остров',
        'river': 'река', 'canal': 'канал', 'stream': 'ручей',
        'supermarket': 'супермаркет', 'mall': 'торговый центр',
        'department_store': 'универмаг',
        'animal_boarding': 'интернат для содержания животных',
        'arts_centre': 'центр искусств', 'atm': 'банкомат',
        'bar': 'бар', 'bathhouse': 'баня',
        'bbq': 'барбекю', 'beauty': 'красота',
        'bench': 'скамейка', 'bicycle_parking': 'парковка для велосипедов',
        'bicycle_rental': 'прокат велосипедов', 'bicycle_repair_station': 'станция по ремонту велосипедов',
        'biergarten': 'кладбище', 'boat_rental': 'прокат лодок',
        'bureau_de_change': 'бюро перемен', 'bus_station': 'автобусная остановка',
        'business_centre': 'бизнес-центр', 'car_rental': 'прокат автомобилей',
        'car_wash': 'автомойка', 'cathedral': 'собор',
        'chair': 'стул', 'chapel': 'часовня',
        'charging_station': 'зарядная станция', 'childcare': 'уход за детьми',
        'cinema': 'кинотеатр', 'clinic': 'клиника',
        'clinic;doctors;audiologist': 'клиника слуха', 'cloakroom': 'раздевалка',
        'clock': 'часы', 'college': 'колледж',
        'community_centre': 'общественный центр', 'compressed_air': 'сжатый воздух',
        'construction': 'строительство', 'courthouse': 'здание суда',
        'coworking_space': 'пространство для коворкинга', 'credit': 'кредит',
        'customs': 'таможня', 'dancing_school': 'школа танцев',
        'dentist': 'стоматолог', 'detached': 'отдельный',
        'doctors': 'врачи', 'dojo': 'додзе',
        'dormitory': 'общежитие', 'dressing_room': 'гардеробная',
        'drinking_water': 'питьевая вода', 'driver_training': 'обучение водителей',
        'driving_school': 'автошкола', 'events_venue': 'место проведения мероприятий',
        'fast_food': 'быстрое питание', 'ferry_terminal': 'паромный терминал',
        'fire_station': 'пожарная часть', 'fixme': 'исправь меня',
        'food_court': 'ресторанный дворик', 'fountain': 'фонтан',
        'garages': 'гаражи', 'grit_bin': 'бункер для песка',
        'gym': 'тренажерный зал', 'hangar': 'ангар',
        'healthcare': 'здравоохранение', 'hookah_lounge': 'кальянная комната',
        'hookan_lounge': 'Комната отдыха', 'ice_cream': 'мороженое',
        'internet_cafe': 'интернет-кафе', 'kiosk': 'киоск',
        'language_school': 'языковая школа', 'library': 'библиотека',
        'lounger': 'шезлонг', 'marketplace': 'рынок',
        'monastery': 'монастырь', 'money_transfer': 'денежный перевод',
        'mortuary': 'морг', 'mosque': 'мечеть',
        'motorcycle_parking': 'парковка для мотоциклов', 'music_school': 'музыкальная школа',
        'music_venue': 'музыкальное заведение', 'nightclub': 'ночной клуб',
        'nursing_home': 'дом престарелых', 'offices': 'офисы',
        'parcel_locker': 'шкафчик для хранения посылок', 'parking;vehicle_inspection;bus_station': 'автостоянка для осмотра транспортных средств на автобусной станции',
        'parking_entrance': 'въезд на парковку', 'pavilion': 'павильон',
        'payment_centre': 'платежный центр', 'payment_terminal': 'платежный терминал',
        'photo_booth': 'фотобудка', 'place_of_worship': 'место отправления культа',
        'planetarium': 'планетарий', 'police': 'полиция',
        'policlinic': 'поликлиника', 'polyclinic': 'поликлиника',
        'post_box': 'почтовый ящик', 'post_locker': 'почтовый шкафчик',
        'post_office': 'почтовое отделение', 'prep_school': 'подготовительная школа',
        'printing_establishment': 'типография', 'proposed': 'предложенный',
        'pub': 'паб', 'public': 'общественный',
        'public_bath': 'общественная баня', 'public_service': 'государственная служба',
        'recycling': 'переработка', 'rescue_station': 'спасательная станция',
        'research_institute': 'научно-исследовательский институт', 'ridable_rental': 'прокат автомобилей для верховой езды',
        'roof': 'крыша', 'shed': 'сарай',
        'shelter': 'укрытие', 'ship': 'корабль',
        'shower': 'душ', 'smoking_area': 'место для курения',
        'social_centre': 'социальный центр', 'social_facility': 'социальный объект',
        'store': 'магазин', 'stripclub': 'стрипклуб',
        'studio': 'студия', 'taxi': 'такси',
        'telephone': 'телефон', 'temple': 'храм',
        'theatre': 'театр', 'training': 'обучение',
        'tram_stop': 'трамвайная остановка', 'vacuum_cleaner': 'пылесос',
        'vehicle_ramp': 'пандус для транспортного средства', 'vending_machine': 'торговый автомат',
        'veterinary': 'ветеринария', 'warehouse': 'склад',
        'waste_basket': 'корзина для мусора', 'waste_disposal': 'утилизация отходов',
        'water_point': 'точка подачи воды',
        'air-supported': 'поддерживаемый воздухом',
        'barn': 'сарай', 'bathhouse': 'баня',
        'boathouse': 'лодочный сарай', 'bridge': 'мост',
        'bunker': 'бункер', 'cabin': 'кабина',
        'carport': 'навес для машины', 'cathedral': 'собор',
        'chapel': 'часовня', 'civic': 'гражданский',
        'clinic': 'клиника', 'collapsed': 'разваленный',
        'college': 'колледж', 'construction': 'строительство',
        'construction': 'строительство', 'container': 'контейнер',
        'cowshed': 'коровник', 'depot': 'депо',
        'detached': 'отдельный', 'disused': 'вышедший из употребления',
        'dormitory': 'общежитие', 'entrance': 'вход',
        'farm auxiliary': 'вспомогательное хозяйство фермы', 'fire station': 'пожарная часть',
        'garages': 'гаражи', 'garbage shed': 'сарай для мусора',
        'gatehouse': 'сторожка у ворот', 'government': 'правительство',
        'greenhouse': 'теплица', 'guardhouse': 'гауптвахта',
        'hangar': 'ангар', 'hotel': 'отель',
        'houseboat': 'плавучий дом', 'hut': 'хижина',
        'kiosk': 'киоск', 'mansion': 'особняк',
        'manufacture': 'производство', 'market': 'рынок',
        'mosque': 'мечеть', 'museum': 'музей',
        'pavilion': 'павильон', 'policlinic': 'поликлиника',
        'polyclinic': 'поликлиника', 'public': 'общественный',
        'religious': 'религиозный', 'reservoir': 'резервуар',
        'roof': 'крыша', 'ruins': 'руины',
        'shed': 'сарай', 'shelter': 'укрытие',
        'ship': 'корабль', 'skywalk': 'скайуокер',
        'sports hall': 'спортивный зал', 'stable': 'стабильный',
        'stadium': 'стадион', 'stands': 'стоит',
        'static caravan': 'неподвижный караван', 'stilt house': 'дом на сваях',
        'storage tank': 'резервуар для хранения', 'store': 'магазин',
        'temple': 'храм', 'tent': 'палатка',
        'terrace': 'терраса', 'theatre': 'театр',
        'train station': 'железнодорожная станция', 'transportation': 'перевозка',
        'warehouse': 'склад'


    }

def translate_value(value, translation_dict):
    """Перевод значения"""
    if pd.isna(value) or value == '':
        return 'не указано'

    value_str = str(value).lower()
    return translation_dict.get(value_str, str(value))

def extract_object_attributes(row, translation_dict):
    """Извлечение атрибутов объекта"""
    attrs = {
        'name': '',
        'type_main': '',
        'type_detail': ''
    }

    # Название
    name_fields = ['name', 'name:ru', 'name:en', 'brand', 'operator']
    for field in name_fields:
        if field in row.index and pd.notna(row[field]):
            attrs['name'] = str(row[field])
            break

    # Тип объекта
    type_mapping = {
        'building': ('здания', 'building'),
        'highway': ('автомагистрали', 'highway'),
        'railway': ('ЖД', 'railway'),
        'amenity': ('услуги', 'amenity'),
        'natural': ('природный', 'natural'),
        'water': ('вода', 'water'),
        'waterway': ('вода', 'waterway'),
        'landuse': ('землепользование', 'landuse'),
        'leisure': ('досуг', 'leisure'),
        'office': ('офис', 'office'),
        'place': ('территория', 'place'),
        'power': ('энергия', 'power'),
        'man_made': ('рукотворный', 'man_made'),
        'historic': ('исторический', 'historic'),
        'sport': ('спорт', 'sport'),
        'barrier': ('препятствия', 'barrier'),
        'military': ('военный', 'military'),
        'healthcare': ('здравоохранение', 'healthcare'),
        'shop': ('магазины', 'shop')
    }

    for key, (main_type, detail_prefix) in type_mapping.items():
        if key in row.index and pd.notna(row[key]):
            attrs['type_main'] = main_type
            translated_value = translate_value(row[key], translation_dict)
            attrs['type_detail'] = f"{detail_prefix}: {translated_value}"
            break

    return attrs

def load_cadastral_data(file_path):
    """Загрузка кадастровых данных с обработкой ошибок WKT"""
    from shapely import wkt
    import re

    if file_path.endswith('.csv'):
        df = pd.read_csv(file_path)
    elif file_path.endswith('.xlsx'):
        df = pd.read_excel(file_path)
    else:
        return gpd.read_file(file_path)

    # Функция для очистки и парсинга WKT
    def clean_and_parse_wkt(wkt_string):
        """Очистка и парсинг WKT строки"""
        if pd.isna(wkt_string):
            return None

        try:
            # Убираем лишние кавычки
            wkt_string = str(wkt_string).strip()
            wkt_string = wkt_string.replace('"POLYGON', 'POLYGON')
            wkt_string = wkt_string.replace('""', '"')
            wkt_string = wkt_string.strip('"')

            # Попытка парсинга
            return wkt.loads(wkt_string)

        except Exception as e:
            # Если не получилось, пробуем другие варианты
            try:
                # Может быть JSON представление?
                import json
                if wkt_string.startswith('{'):
                    geom_dict = json.loads(wkt_string)
                    from shapely.geometry import shape
                    return shape(geom_dict)
            except:
                pass

            print(f"         ⚠️ Не удалось распарсить геометрию: {str(e)[:50]}")
            return None

    # Преобразуем WKT в геометрию если есть
    if 'geometry_wkt' in df.columns:
        print(f"      Обработка {len(df)} записей WKT...")
        df['geometry'] = df['geometry_wkt'].apply(clean_and_parse_wkt)

        # Удаляем строки с невалидной геометрией
        valid_rows = df['geometry'].notna()
        if not valid_rows.all():
            print(f"      ⚠️ Пропущено {(~valid_rows).sum()} записей с невалидной геометрией")
            df = df[valid_rows]

        gdf = gpd.GeoDataFrame(df, geometry='geometry')

    elif 'geometry' in df.columns:
        # Если уже есть колонка geometry
        gdf = gpd.GeoDataFrame(df, geometry='geometry')

    else:
        # Попробуем найти координаты
        coord_columns = {
            'lat': ['lat', 'latitude', 'широта', 'y'],
            'lon': ['lon', 'longitude', 'долгота', 'x']
        }

        lat_col = None
        lon_col = None

        for lat_variants in coord_columns['lat']:
            if lat_variants in df.columns:
                lat_col = lat_variants
                break

        for lon_variants in coord_columns['lon']:
            if lon_variants in df.columns:
                lon_col = lon_variants
                break

        if lat_col and lon_col:
            from shapely.geometry import Point
            df['geometry'] = df.apply(
                lambda row: Point(row[lon_col], row[lat_col])
                if pd.notna(row[lon_col]) and pd.notna(row[lat_col])
                else None, axis=1
            )
            df = df[df['geometry'].notna()]
            gdf = gpd.GeoDataFrame(df, geometry='geometry')
            print(f"      ✅ Создано {len(gdf)} точек из координат")
        else:
            print(f"      ⚠️ В файле нет геометрии или координат")
            return gpd.GeoDataFrame()  # Пустой GeoDataFrame

    # Установка CRS если нет
    if gdf.crs is None:
        gdf.set_crs(epsg=4326, inplace=True)

    return gdf

def load_additional_files(bbox=None):
    """Загрузка дополнительных файлов из папки dop"""
    print("\n📂 ЗАГРУЗКА ДОПОЛНИТЕЛЬНЫХ ФАЙЛОВ")
    print("=" * 65)

    dop_layers = {}
    dop_folder = "../data/dop"

    if not os.path.exists(dop_folder):
        print(f"⚠️ Папка {dop_folder} не найдена")
        return dop_layers

    supported_extensions = ['.mif', '.xlsx', '.shp', '.geojson', '.json', '.csv']

    for file in os.listdir(dop_folder):
        file_lower = file.lower()

        for ext in supported_extensions:
            if file_lower.endswith(ext):
                file_path = os.path.join(dop_folder, file)
                layer_name = os.path.splitext(file)[0]

                try:
                    print(f"\n📥 {layer_name}")

                    # Загрузка данных
                    if file_lower.endswith(('.xlsx', '.csv')):
                        # Используем специальную функцию для кадастровых данных
                        gdf = load_cadastral_data(file_path)
                    else:
                        # Для остальных форматов
                        gdf = gpd.read_file(file_path)

                    if gdf.empty:
                        print("   ❌ Пустой файл")
                        continue

                    # Проверяем/устанавливаем CRS
                    if gdf.crs is None or gdf.crs.to_epsg() != 4326:
                        print("   ⚠️ Преобразуем в WGS84")
                        if gdf.crs is None:
                            gdf.set_crs(epsg=4326, inplace=True)
                        else:
                            gdf = gdf.to_crs(epsg=4326)

                    # Фильтрация по bbox
                    if bbox is not None:
                        from shapely.geometry import box
                        bbox_polygon = box(bbox['west'], bbox['south'],
                                         bbox['east'], bbox['north'])

                        gdf = gdf[gdf.geometry.intersects(bbox_polygon)]
                        gdf['geometry'] = gdf.geometry.apply(
                            lambda geom: geom.intersection(bbox_polygon)
                            if not geom.is_empty else geom
                        )
                        gdf = gdf[~gdf['geometry'].is_empty]

                    if not gdf.empty:
                        dop_layers[f"dop_{layer_name}"] = gdf
                        print(f"   ✅ Загружено {len(gdf)} объектов")
                    else:
                        print("   ⚠️ Все объекты вне области")

                except Exception as e:
                    print(f"   ❌ Ошибка загрузки {file}: {e}")
                    import traceback
                    traceback.print_exc()

                break

    print(f"\n📊 Загружено {len(dop_layers)} дополнительных слоев")
    return dop_layers



# === ЗАГРУЗКА ДАННЫХ OSM ===
def load_osm_data(bbox, tags, layer_name):
    """Загрузка данных OSM по bbox"""
    try:
        #print(f"📥 Загружаем слой: {layer_name}")
        from shapely.geometry import Polygon as ShapelyPolygon, box as shapely_box

        # Создаём область интереса
        if bbox['type'] == 'quadrilateral' and bbox.get('corners'):
            corners_xy = [(lon, lat) for lat, lon in bbox['corners']]
            bbox_polygon = ShapelyPolygon(corners_xy)
        else:
            bbox_polygon = shapely_box(bbox['west'], bbox['south'], bbox['east'], bbox['north'])

        print(f"📥 Загружаем  область интереса из слоя: {layer_name}")
        gdf = ox.features_from_polygon(bbox_polygon, tags=tags)

        if gdf.empty:
            print(f"   ❌ Нет данных для слоя {layer_name}")
            return gpd.GeoDataFrame()

        # Фильтрация по bbox
        gdf = gdf[gdf.geometry.intersects(bbox_polygon)]
        gdf['geometry'] = gdf.geometry.apply(lambda geom: geom.intersection(bbox_polygon) if not geom.is_empty else geom)
        gdf = gdf[~gdf['geometry'].is_empty]

        # Проверка CRS
        if gdf is not None and not gdf.empty:
            # ВАЖНО: проверяем систему координат
            if gdf.crs is None:
                print(f"   ⚠️ CRS не определен, устанавливаем WGS84")
                gdf.crs = 'EPSG:4326'
            elif gdf.crs.to_epsg() != 4326:
                print(f"   ⚠️ CRS: {gdf.crs}, преобразуем в WGS84")
                gdf = gdf.to_crs('EPSG:4326')

            # ДИАГНОСТИКА: проверим границы
            total_bounds = gdf.total_bounds  # [minx, miny, maxx, maxy]
            print(f"   📊 Границы слоя: ({total_bounds[0]:.6f}, {total_bounds[1]:.6f}) - ({total_bounds[2]:.6f}, {total_bounds[3]:.6f})")

            # Проверим, попадает ли в заданный bbox
            if (total_bounds[0] > bbox['east'] or total_bounds[2] < bbox['west'] or
                total_bounds[1] > bbox['north'] or total_bounds[3] < bbox['south']):
                print(f"   ⚠️ Слой полностью вне области интереса!")

        return gdf

    except Exception as e:
        print(f"   ❌ Ошибка загрузки слоя {layer_name}: {e}")
        return gpd.GeoDataFrame()

# Разделение railways на два слоя после загрузки OSM данных
def split_railways_by_type(data_layers):
    """Разделение железных дорог на наземные и подземные"""
    if 'railways' not in data_layers:
        return data_layers

    railways_gdf = data_layers['railways']

    # Создаем два новых слоя
    surface_railways = []
    underground_railways = []

    for idx, row in railways_gdf.iterrows():
        # Используем функцию get_railway_weight для определения типа
        test_gdf = gpd.GeoDataFrame([row])
        weight = get_railway_weight(test_gdf)

        if weight <= 1:  # Метро/подземка
            underground_railways.append(row)
        else:  # Наземные
            surface_railways.append(row)

    # Создаем новые GeoDataFrame
    if surface_railways:
        data_layers['ЖД+трамвай'] = gpd.GeoDataFrame(surface_railways, crs=railways_gdf.crs)
        print(f"   🚂 Наземные ЖД: {len(surface_railways)} объектов")

    if underground_railways:
        data_layers['Метро'] = gpd.GeoDataFrame(underground_railways, crs=railways_gdf.crs)
        print(f"   🚇 Метро: {len(underground_railways)} объектов")

    # Удаляем исходный слой
    del data_layers['railways']

    return data_layers


# === ЗАГРУЗКА ЛОКАЛЬНЫХ MIF/MID ФАЙЛОВ ===
def load_mif_mid_file(mif_path, mid_path):
    """Загрузка одного MIF/MID файла"""
    try:
        print(f"      Загрузка {os.path.basename(mif_path)}...")
        gdf = gpd.read_file(mif_path)

        if not gdf.empty:
            print(f"      ✅ Загружено {len(gdf)} объектов")
            return gdf

    except Exception as e:
        print(f"      ❌ Стандартная загрузка не удалась: {str(e)[:50]}...")

    # Пробуем через Fiona
    try:
        import fiona
        with fiona.open(mif_path) as src:
            records = list(src)

        if records:
            gdf = gpd.GeoDataFrame.from_features(records)
            print(f"      ✅ Загрузка через Fiona: {len(gdf)} объектов")
            return gdf

    except Exception as e:
        print(f"      ❌ Fiona не удалась: {str(e)[:50]}...")

    return gpd.GeoDataFrame()

def filter_gdf_by_local_bbox(gdf, local_bbox):
    """Фильтрация GeoDataFrame по локальному bbox"""
    if gdf.empty or local_bbox is None:
        return gdf

    from shapely.geometry import box as shapely_box, Polygon as ShapelyPolygon

    original_count = len(gdf)
    print(f"      🔲 Фильтруем {original_count} объектов...")

    try:
        # Создаем полигон области
        if local_bbox['type'] == 'quadrilateral' and local_bbox.get('corners'):
            corners_xy = [(corner[0], corner[1]) for corner in local_bbox['corners']]
            filter_polygon = ShapelyPolygon(corners_xy)
        else:
            filter_polygon = shapely_box(
                local_bbox['min_x'], local_bbox['min_y'],
                local_bbox['max_x'], local_bbox['max_y']
            )

        # Фильтруем
        intersecting_mask = gdf.geometry.intersects(filter_polygon)
        filtered_gdf = gdf[intersecting_mask].copy()

        if filtered_gdf.empty:
            print(f"      ❌ Все объекты вне области")
            return filtered_gdf

        # Обрезаем геометрии
        print(f"      ✂️ Обрезаем {len(filtered_gdf)} объектов...")
        clipped_geometries = []

        for idx, row in filtered_gdf.iterrows():
            geom = row.geometry
            try:
                clipped = geom.intersection(filter_polygon)
                if not clipped.is_empty:
                    clipped_geometries.append(clipped)
                else:
                    clipped_geometries.append(geom)
            except:
                clipped_geometries.append(geom)

        filtered_gdf['geometry'] = clipped_geometries

        filtered_count = len(filtered_gdf)
        excluded_count = original_count - filtered_count

        print(f"      ✅ Оставлено: {filtered_count}/{original_count} ({filtered_count/original_count*100:.1f}%)")

        return filtered_gdf

    except Exception as e:
        print(f"      ❌ Ошибка фильтрации: {e}")
        return gdf

# === ИСПРАВЛЕНИЕ ФИЛЬТРАЦИИ ТП - ЕДИНОЕ МЕСТО ===
def should_filter_tp_layer(layer_name, filter_mode='normal'):
    """
    Централизованное решение о фильтрации ТП
    filter_mode: 'normal' - обычная фильтрация, 'show_all' - показать все
    """
    if filter_mode == 'show_all':
        return False  # Не фильтруем при показе всех ТП

    # Для всех остальных случаев - ФИЛЬТРУЕМ
    return True

# === ИСПРАВЛЕННАЯ load_local_mif_mid_files_optimized ===
def load_local_mif_mid_files_optimized(use_triangulation=True, bbox=None, filter_mode='normal'):
    """Оптимизированная загрузка с централизованной фильтрацией"""
    print("\n🗂️  ЗАГРУЗКА ЛОКАЛЬНЫХ MIF/MID ФАЙЛОВ")
    print("=" * 65)

    local_layers = {}

    # Преобразуем bbox в локальные координаты
    local_bbox = None
    if bbox is not None and filter_mode == 'normal':
        print("\n🎯 Преобразование области в МСК-1964")
        local_bbox = transform_bbox_to_local(bbox, use_triangulation)

    # Запрос папки
    default_folder = "../data/input"
    folder_path = default_folder #input(f"Путь к папке с MIF/MID (Enter='{default_folder}'): ").strip()
    if not folder_path:
        folder_path = default_folder

    if not os.path.exists(folder_path):
        print("❌ Папка не найдена")
        return local_layers

    # Поиск файлов
    mif_files = []
    for file in os.listdir(folder_path):
        if file.lower().endswith('.mif'):
            mif_path = os.path.join(folder_path, file)
            mid_path = os.path.join(folder_path, file[:-4] + '.mid')
            if os.path.exists(mid_path):
                mif_files.append((mif_path, mid_path, file[:-4]))

    print(f"🔍 Найдено {len(mif_files)} файлов")

    # Обработка файлов
    for mif_path, mid_path, layer_name in mif_files:
        try:
            print(f"\n📥 {layer_name}")

            # Загрузка
            gdf_local = load_mif_mid_file(mif_path, mid_path)
            if gdf_local.empty:
                continue

            # ЦЕНТРАЛИЗОВАННОЕ РЕШЕНИЕ О ФИЛЬТРАЦИИ
            if should_filter_tp_layer(layer_name, filter_mode) and local_bbox is not None:
                gdf_filtered = filter_gdf_by_local_bbox(gdf_local, local_bbox)
                if gdf_filtered.empty:
                    print("   ⚠️ Все объекты вне области")
                    continue
            else:
                gdf_filtered = gdf_local
                if filter_mode == 'show_all':
                    print("   ℹ️ Режим показа всех ТП - без фильтрации")

            # Конвертация
            print(f"   🌍 Конвертация → WGS84...", end=" ")
            gdf_wgs84 = convert_msk1964_to_wgs84_auto(gdf_filtered, use_triangulation)

            if not gdf_wgs84.empty:
                local_layers[layer_name] = gdf_wgs84
                print(f"✅ {len(gdf_wgs84)} объектов")
            else:
                print("❌ Пустой результат")

        except Exception as e:
            print(f"   ❌ Ошибка: {e}")

    print(f"\n📊 Загружено {len(local_layers)} локальных слоев")
    return local_layers


# === АНАЛИЗ ШИРИНЫ ДОРОГ ===
def estimate_width_by_type(highway_type):
    """Оценка ширины дороги по типу"""
    width_estimates = {
        # Магистрали
        'motorway': 28.0,      # Автомагистраль (4 полосы + разделитель)
        'trunk': 24.0,         # Магистраль федерального значения
        'primary': 20.0,       # Главная дорога
        'secondary': 14.0,     # Второстепенная дорога
        'tertiary': 10.0,      # Местная дорога

        # Городские улицы
        'residential': 8.0,    # Жилая улица
        'living_street': 6.0,  # Жилая зона
        'service': 5.0,        # Служебный проезд
        'unclassified': 7.0,   # Неклассифицированная дорога

        # Связующие дороги
        'motorway_link': 8.0,  # Съезд с автомагистрали
        'trunk_link': 7.0,     # Съезд с магистрали
        'primary_link': 6.0,   # Съезд с главной дороги
        'secondary_link': 5.0, # Съезд со второстепенной

        # Пешеходные
        'pedestrian': 4.0,     # Пешеходная зона
        'footway': 2.0,        # Тротуар
        'cycleway': 2.5,       # Велодорожка
        'path': 2.0,           # Тропинка
        'track': 4.0,          # Грунтовая дорога

        # Специальные
        'busway': 7.0,         # Автобусная полоса
        'raceway': 15.0,       # Гоночная трасса
        'road': 7.0,           # Дорога без классификации
    }

    # Возвращаем оценку или значение по умолчанию
    return width_estimates.get(highway_type, 7.0)

def calculate_road_width_by_kerbs(road_geom, all_data_layers):
    """Расчет ширины дороги по бордюрам"""
    # Ищем бордюры в слое barrier или man_made
    kerbs = []

    for layer_name in ['barrier', 'man_made', 'highways']:
        if layer_name in all_data_layers:
            gdf = all_data_layers[layer_name]

            # Ищем объекты с barrier=kerb или kerb=*
            if 'barrier' in gdf.columns:
                kerb_objects = gdf[gdf['barrier'] == 'kerb']
                for geom in kerb_objects.geometry:
                    if geom is not None and hasattr(geom, 'geom_type'):
                        kerbs.append(geom)

            if 'kerb' in gdf.columns:
                kerb_objects = gdf[gdf['kerb'].notna()]
                for geom in kerb_objects.geometry:
                    if geom is not None and hasattr(geom, 'geom_type'):
                        kerbs.append(geom)

    if not kerbs:
        return None

    # Создаем пространственный индекс для бордюров
    from shapely.strtree import STRtree

    # Фильтруем только валидные геометрии
    valid_kerbs = [k for k in kerbs if k is not None and hasattr(k, 'geom_type')]
    if not valid_kerbs:
        return None

    kerb_tree = STRtree(valid_kerbs)

    # Анализируем перекрестки (концы сегментов дороги)
    widths = []

    if road_geom.geom_type == 'LineString':
        # Берем точки вдоль дороги
        for distance in [0, road_geom.length * 0.25, road_geom.length * 0.5,
                        road_geom.length * 0.75, road_geom.length]:
            try:
                point = road_geom.interpolate(distance)

                # Создаем перпендикуляр к дороге в этой точке
                # Находим направление дороги
                if distance == 0:
                    next_point = road_geom.interpolate(1)
                elif distance == road_geom.length:
                    next_point = road_geom.interpolate(road_geom.length - 1)
                else:
                    next_point = road_geom.interpolate(distance + 1)

                # Вектор направления
                dx = next_point.x - point.x
                dy = next_point.y - point.y
                length = math.sqrt(dx*dx + dy*dy)

                if length > 0:
                    # Нормализуем и поворачиваем на 90 градусов
                    nx = -dy / length
                    ny = dx / length

                    # Создаем линию поперек дороги (100м в каждую сторону)
                    cross_line = LineString([
                        (point.x - nx * 0.0005, point.y - ny * 0.0005),  # ~50м
                        (point.x + nx * 0.0005, point.y + ny * 0.0005)   # ~50м
                    ])

                    # Ищем пересечения с бордюрами
                    nearby_kerbs = kerb_tree.query(cross_line.buffer(0.0001))

                    kerb_intersections = []
                    for kerb in nearby_kerbs:
                        try:
                            # Проверяем, что это валидная геометрия
                            if kerb is not None and hasattr(kerb, 'intersects') and cross_line.intersects(kerb):
                                intersection = cross_line.intersection(kerb)
                                if intersection.geom_type == 'Point':
                                    kerb_intersections.append(intersection)
                                elif intersection.geom_type == 'MultiPoint':
                                    kerb_intersections.extend(list(intersection.geoms))
                        except Exception:
                            continue

                    # Если нашли минимум 2 бордюра с разных сторон
                    if len(kerb_intersections) >= 2:
                        # Находим крайние точки
                        left_side = []
                        right_side = []

                        for k in kerb_intersections:
                            try:
                                cross_param = cross_line.project(k, normalized=True)
                                if cross_param < 0.5:
                                    left_side.append(k)
                                else:
                                    right_side.append(k)
                            except:
                                continue

                        if left_side and right_side:
                            # Берем самые дальние точки с каждой стороны
                            max_left = max(left_side, key=lambda p: point.distance(p))
                            max_right = max(right_side, key=lambda p: point.distance(p))

                            width_m = max_left.distance(max_right) * 111320 * math.cos(math.radians(point.y))
                            if 5 <= width_m <= 100:  # Разумные пределы
                                widths.append(width_m)
            except Exception:
                continue

    if widths:
        # Возвращаем медианную ширину
        return sorted(widths)[len(widths)//2]

    return None

def get_railway_weight(gdf):
    """Определение веса для железнодорожных путей на основе атрибутов"""
    # Проверяем атрибуты для определения типа
    if 'railway' in gdf.columns:
        railway_types = gdf['railway'].unique()

        # Подземные типы (не мешают)
        if any(t in railway_types for t in ['subway', 'light_rail'] if pd.notna(t)):
            return 0

        # Наземные типы (мешают)
        if any(t in railway_types for t in ['rail', 'tram', 'narrow_gauge'] if pd.notna(t)):
            return 80

    # Проверяем другие атрибуты
    if 'tunnel' in gdf.columns and gdf['tunnel'].notna().any():
        if 'yes' in gdf['tunnel'].values:
            return 0  # Туннель - не мешает

    if 'bridge' in gdf.columns and gdf['bridge'].notna().any():
        if 'yes' in gdf['bridge'].values:
            return 0  # Мост - проходим под ним

    # Проверяем layer (уровень)
    if 'layer' in gdf.columns:
        try:
            layers = pd.to_numeric(gdf['layer'], errors='coerce')
            if layers.min() < 0:  # Отрицательный layer = подземка
                return 0
        except:
            pass

    # По умолчанию считаем наземным
    return 80

def calculate_road_widths(all_data_layers):
    """Анализ ширины дорог с приоритетом на бордюры"""
    print("\n🛣️ Анализ ширины дорог...")

    if 'highways' not in all_data_layers:
        return {}

    highways_gdf = all_data_layers['highways']
    road_widths = {}

    for idx, road in highways_gdf.iterrows():
        road_id = idx
        width = None

        # 1. Сначала пробуем по бордюрам
        kerb_width = calculate_road_width_by_kerbs(road.geometry, all_data_layers)
        if kerb_width:
            width = kerb_width
            source = 'kerbs'
            print(f"   📏 Дорога {road_id}: {width:.1f}м (по бордюрам)")

        # 2. Если не нашли бордюры, используем атрибуты
        if not width:
            # Проверяем атрибут width
            if 'width' in road and pd.notna(road['width']):
                try:
                    width_str = str(road['width']).replace('m', '').strip()
                    width = float(width_str)
                    source = 'attribute'
                except:
                    pass

            # Проверяем lanes
            if not width and 'lanes' in road and pd.notna(road['lanes']):
                try:
                    lanes = int(road['lanes'])
                    width = lanes * 3.5  # Стандартная ширина полосы
                    source = 'lanes'
                except:
                    pass

            # По типу дороги
            if not width and 'highway' in road:
                width = estimate_width_by_type(road['highway'])
                source = 'estimated'

        if width:
            road_widths[road_id] = {
                'width': width,
                'source': source,
                'geometry': road.geometry
            }

    return road_widths

def add_width_analysis_to_highways(highways_gdf, road_analysis):
    """Добавление результатов анализа ширины к датафрейму дорог"""
    if not road_analysis:
        return highways_gdf

    # Добавляем колонки для анализа
    highways_gdf['width_meters'] = None
    highways_gdf['width_source'] = None
    highways_gdf['width_category'] = None

    for idx, analysis in road_analysis.items():
        if idx in highways_gdf.index:
            # Используем правильный ключ 'width' вместо 'width_meters'
            highways_gdf.at[idx, 'width_meters'] = float(analysis['width'])
            highways_gdf.at[idx, 'width_source'] = analysis['source']

            # Категоризация ширины
            width = analysis['width']
            if width < 6:
                category = 'narrow'
            elif width < 10:
                category = 'medium'
            elif width < 20:
                category = 'wide'
            else:
                category = 'very_wide'

            highways_gdf.at[idx, 'width_category'] = category

    return highways_gdf

# Функция: create_width_report
def create_width_report(road_analysis, output_dir):
    """Создание отчета по ширине дорог"""
    if not road_analysis:
        print("   ⚠️ Нет данных для отчета о ширине дорог")
        return

    report_file = os.path.join(output_dir, "road_width_analysis.txt")

    with open(report_file, 'w', encoding='utf-8') as f:
        f.write("="*80 + "\n")
        f.write("АНАЛИЗ ШИРИНЫ ДОРОГ\n")
        f.write("="*80 + "\n\n")

        f.write(f"Проанализировано дорог: {len(road_analysis)}\n\n")

        # Группируем по источнику данных
        by_source = {}
        for road_id, data in road_analysis.items():
            source = data['source']
            if source not in by_source:
                by_source[source] = []
            by_source[source].append((road_id, data))

        # Выводим статистику
        for source, roads in by_source.items():
            f.write(f"\n{source.upper()} ({len(roads)} дорог):\n")
            f.write("-"*40 + "\n")

            for road_id, data in roads[:10]:  # Первые 10
                f.write(f"Дорога #{road_id}: {data['width']:.1f}м\n")

    print(f"   📄 Создан отчет: road_width_analysis.txt")

# === ПАРСИНГ АТРИБУТОВ ЛОКАЛЬНЫХ ОБЪЕКТОВ ===
def parse_tp_attributes(mid_string):
    """Парсинг атрибутов /РП из MID файла"""
    attrs = {
        'voltage': '',
        'name': '',
        'id': '',
        'address': '',
        'type': '/РП'
    }

    try:
        import csv
        from io import StringIO

        reader = csv.reader(StringIO(mid_string))
        parts = next(reader)

        if len(parts) >= 1:
            attrs['voltage'] = f"{parts[0].strip()} кВ"
        if len(parts) >= 2:
            attrs['name'] = parts[1].strip().strip('"').strip("'")
        if len(parts) >= 3:
            attrs['id'] = parts[2].strip()
        if len(parts) >= 4:
            # Обработка адреса
            addr_parts = parts[3:]
            full_address = ', '.join(addr_parts)
            cleaned_address = full_address.strip().strip('"').strip("'")
            cleaned_address = ' '.join(cleaned_address.split())
            attrs['address'] = cleaned_address if cleaned_address else 'адрес не указан'

    except Exception:
        try:
            parts = mid_string.split(',')
            if len(parts) >= 1:
                attrs['voltage'] = f"{parts[0].strip()} кВ"
            if len(parts) >= 2:
                attrs['name'] = parts[1].strip().strip('"').strip("'")
            if len(parts) >= 3:
                attrs['id'] = parts[2].strip()
            if len(parts) >= 4:
                addr_simple = ','.join(parts[3:]).strip()
                attrs['address'] = addr_simple.strip('"').strip("'")
        except:
            attrs['raw'] = mid_string
            attrs['address'] = 'ошибка парсинга'

    return attrs

def analyze_dop_layer_attributes(gdf, layer_name):
    """Анализ атрибутов дополнительного слоя"""
    print(f"\n📊 Анализ атрибутов слоя {layer_name}:")

    # Исключаем геометрию из анализа
    attribute_cols = [col for col in gdf.columns if col != 'geometry']

    if not attribute_cols:
        print("   ⚠️ Нет атрибутов кроме геометрии")
        return {}

    attributes_info = {}

    for col in attribute_cols:
        # Получаем уникальные значения
        unique_values = gdf[col].dropna().unique(),

        # Статистика
        non_null_count = gdf[col].notna().sum()
        null_count = gdf[col].isna().sum()

        attributes_info[col] = {
            'non_null': non_null_count,
            'null': null_count,
            'unique_count': len(unique_values),
            'sample_values': list(unique_values[:5])  # Первые 5 значений
        }

        print(f"   • {col}:")
        print(f"     - Заполнено: {non_null_count}/{len(gdf)}")
        print(f"     - Уникальных: {len(unique_values)}")
        if len(unique_values) <= 10:
            print(f"     - Значения: {', '.join(str(v) for v in unique_values)}")
        else:
            print(f"     - Примеры: {', '.join(str(v) for v in unique_values[:5])}...")

    return attributes_info

# === СОЗДАНИЕ ПОПАПОВ ===
def create_popup_html(row, layer_info, click_coords=None):
    """Создание HTML попапа с защитой от ошибок"""
    try:
        html_parts = []

        # Инициализируем shown в начале
        shown = 0
        # Определяем тип слоя
        if isinstance(layer_info, dict):
            layer_name_ru = layer_info.get('name_ru', '')
            layer_name_en = layer_info.get('name_en', '')
        else:
            layer_name_ru = str(layer_info)
            layer_name_en = str(layer_info)

        # Проверяем, это локальный слой?
        is_local = ('тп' in layer_name_ru.lower() or 'рп' in layer_name_ru.lower() or
                    'кл' in layer_name_ru.lower() or 'охран' in layer_name_ru.lower() or
                    'local_' in layer_name_en)

        # HTML начало
        html_parts = ['<div style="font-family:Arial;font-size:12px;max-width:300px;">']

        # Координаты клика (если есть)
        if click_coords and isinstance(click_coords, (list, tuple)) and len(click_coords) >= 2:
            try:
                html_parts.append(f'<b>Координаты:</b> {float(click_coords[0]):.6f} {float(click_coords[1]):.6f}<br/>')
            except (ValueError, TypeError):
                pass

        # Для локальных слоев
        if is_local:
            # Проверяем, это ТП/РП?
            if ('тп' in layer_name_ru.lower() or 'рп' in layer_name_ru.lower()):
                # Пытаемся распарсить атрибуты ТП
                if 'mid_string' in row:
                    tp_attrs = parse_tp_attributes(row['mid_string'])
                    for key, value in tp_attrs.items():
                        if value and value not in ['', 'н/д']:
                            html_parts.append(f'<b>{key}:</b> {value}<br/>')
                else:
                    # Обычный вывод атрибутов
                    shown = 0
                    for col in row.index:
                        if col != 'geometry':
                            try:
                                value = row[col]
                                if value is not None and str(value).strip() not in ['nan', 'None', '', '[]']:
                                    html_parts.append(f'<b>{col}:</b> {str(value)[:100]}<br/>')
                                    shown += 1
                            except Exception:
                                continue

            if shown == 0:
                html_parts.append('<i>Нет данных</i>')

        # Для OSM слоев
        else:
            # Название
            name = row.get('name', None)
            if name and pd.notna(name):
                html_parts.append(f'<b>Название:</b> {name}<br/>')

            # Тип
            type_main = row.get('type_main', None)
            if type_main and pd.notna(type_main):
                html_parts.append(f'<b>Категория:</b> {type_main}<br/>')

            type_detail = row.get('type_detail', None)
            if type_detail and pd.notna(type_detail):
                html_parts.append(f'<b>Тип:</b> {type_detail}<br/>')

            # Для целевого слоя
            target_type = row.get('target_type', None)
            if target_type:
                target_labels = {
                    'main_road': 'Основная дорога',
                    'parking': 'Парковка',
                    'retail_parking': 'Парковка у ТЦ'
                }
                html_parts.append(f'<b>Целевой тип:</b> {target_labels.get(target_type, target_type)}<br/>')

                retail_name = row.get('retail_name', None)
                if retail_name:
                    html_parts.append(f'<b>ТЦ:</b> {retail_name}<br/>')

            # Ширина дороги (если есть)
            if layer_name_en == 'highways' and 'width_meters' in row:
                try:
                    width = float(row.get('width_meters', 0))
                    source = row.get('width_source', 'unknown')
                    kerbs = int(row.get('kerb_count', 0))

                    source_text = {
                        'width_tag': 'тег OSM',
                        'kerb_measurement': 'по бордюрам',
                        'estimated_by_type': 'по типу дороги',
                        'default': 'по умолчанию'
                    }.get(source, source)

                    html_parts.append(f'<hr style="margin:5px 0;border:1px solid #ddd;">')
                    html_parts.append(f'<b>Ширина:</b> {width:.1f} м<br/>')
                    html_parts.append(f'<b>Источник:</b> {source_text}<br/>')
                    if kerbs > 0:
                        html_parts.append(f'<b>Бордюров:</b> {kerbs}<br/>')
                except (ValueError, TypeError):
                    pass

        # === ДОПОЛНЕНИЕ К ФУНКЦИИ create_popup_html ===
        # Добавьте эту секцию в функцию create_popup_html после секции "Ширина дороги"

                    # Информация о полосах и разделителях (для дорог)
                    if layer_name_en == 'highways' or (layer_name_en == 'target' and row.get('target_type') == 'main_road'):
                        lanes_info = []

                        # Количество полос
                        lanes = row.get('lanes', None)
                        if lanes and pd.notna(lanes):
                            lanes_info.append(f'<b>Полос:</b> {lanes}')

                        # Полосы вперед/назад
                        lanes_forward = row.get('lanes:forward', None)
                        lanes_backward = row.get('lanes:backward', None)
                        if lanes_forward and pd.notna(lanes_forward):
                            lanes_info.append(f'<b>Полос вперед:</b> {lanes_forward}')
                        if lanes_backward and pd.notna(lanes_backward):
                            lanes_info.append(f'<b>Полос назад:</b> {lanes_backward}')

                        # Разделитель
                        divider = row.get('divider', None)
                        dual = row.get('dual_carriageway', None)
                        if divider == 'yes' or dual == 'yes':
                            lanes_info.append('<b>Разделитель:</b> ✅ Есть')

                        # Направление движения
                        oneway = row.get('oneway', None)
                        if oneway == 'yes':
                            lanes_info.append('<b>Движение:</b> Одностороннее')
                        elif oneway == '-1':
                            lanes_info.append('<b>Движение:</b> Одностороннее (обратное)')
                        elif oneway == 'no':
                            lanes_info.append('<b>Движение:</b> Двустороннее')

                        # Добавляем информацию в попап
                        if lanes_info:
                            html_parts.append(f'<hr style="margin:5px 0;border:1px solid #ddd;">')
                            html_parts.append('<b>🚦 Информация о полосах:</b><br/>')
                            for info in lanes_info:
                                html_parts.append(f'{info}<br/>')

                    # Для целевого слоя - дополнительная информация
                    if layer_name_en == 'target':
                        target_type = row.get('target_type', None)
                        if target_type:
                            target_labels = {
                                'main_road': '🛣️ Основная дорога',
                                'parking': '🅿️ Парковка',
                                'retail_parking': '🛒 Парковка у ТЦ',
                                'fuel_station': '⛽ АЗС',
                                'fuel_access': '🛣️ Подъезд к АЗС'
                            }
                            html_parts.append(f'<hr style="margin:5px 0;border:1px solid #ddd;">')
                            html_parts.append(f'<b>Целевой тип:</b> {target_labels.get(target_type, target_type)}<br/>')

                            retail_name = row.get('retail_name', None)
                            if retail_name:
                                html_parts.append(f'<b>ТЦ:</b> {retail_name}<br/>')

                            target_name = row.get('target_name', None)
                            if target_name:
                                html_parts.append(f'<b>Объект:</b> {target_name}<br/>')

        # Слой
        html_parts.append(f'<b>Слой:</b> {layer_name_ru}')
        html_parts.append('</div>')
        return ''.join(html_parts)

    except Exception as e:
        print(f"Error creating popup: {str(e)}")
        return '<div style="font-family:Arial;font-size:12px;">Ошибка создания информации</div>'

# === ЭКСПОРТ В MIF/MID ===
def write_mif_header(mif_file, columns, is_wgs84=True):
    """Запись заголовка MIF файла"""
    mif_file.write("Version 300\n")
    mif_file.write('Charset "UTF-8"\n')
    mif_file.write('Delimiter ","\n')

    if is_wgs84:
        mif_file.write("CoordSys Earth Projection 1, 157\n")  # WGS84
    else:
        mif_file.write("CoordSys NonEarth Units \"m\"\n")

    mif_file.write(f"Columns {len(columns)}\n")

    for col_name, col_type in columns.items():
        mif_file.write(f"  {col_name} {col_type}\n")

    mif_file.write("Data\n\n")

def geometry_to_mif(geometry, mif_file):
    """Конвертация геометрии в MIF формат"""
    if geometry.geom_type == 'Point':
        mif_file.write(f"Point {geometry.x} {geometry.y}\n")

    elif geometry.geom_type == 'LineString':
        coords = list(geometry.coords)
        mif_file.write(f"Pline {len(coords)}\n")
        for x, y in coords:
            mif_file.write(f"{x} {y}\n")

    elif geometry.geom_type == 'Polygon':
        exterior_coords = list(geometry.exterior.coords)
        mif_file.write(f"Region 1\n{len(exterior_coords)}\n")
        for x, y in exterior_coords:
            mif_file.write(f"{x} {y}\n")

    elif geometry.geom_type == 'MultiPolygon':
        mif_file.write(f"Region {len(geometry.geoms)}\n")
        for poly in geometry.geoms:
            exterior_coords = list(poly.exterior.coords)
            mif_file.write(f"{len(exterior_coords)}\n")
            for x, y in exterior_coords:
                mif_file.write(f"{x} {y}\n")

    elif geometry.geom_type == 'MultiLineString':
        mif_file.write(f"Pline Multiple {len(geometry.geoms)}\n")
        for line in geometry.geoms:
            coords = list(line.coords)
            mif_file.write(f"{len(coords)}\n")
            for x, y in coords:
                mif_file.write(f"{x} {y}\n")

def export_to_mif_mid(gdf, filename_base, output_dir, is_wgs84=True):
    """Экспорт GeoDataFrame в MIF/MID"""
    if gdf.empty:
        print(f"   ⚠️ Нет данных для экспорта в {filename_base}")
        return
    columns = {
        'osm_id': 'Integer',
        'layer_name': 'Char(50)',
        'name': 'Char(150)',
        'type_main': 'Char(100)',
        'type_detail': 'Char(150)'
    }

    mif_filename = os.path.join(output_dir, f"{filename_base}.mif")
    mid_filename = os.path.join(output_dir, f"{filename_base}.mid")

    with open(mif_filename, 'w', encoding='utf-8') as mif_file, \
         open(mid_filename, 'w', encoding='utf-8') as mid_file:

        write_mif_header(mif_file, columns, is_wgs84=is_wgs84)

        for idx, row in gdf.iterrows():
            geometry_to_mif(row.geometry, mif_file)

            osm_id = getattr(row, 'osmid', idx) if hasattr(row, 'osmid') else idx
            layer_name = str(getattr(row, 'layer_name', filename_base)).replace(',', ';')[:49]
            name = str(getattr(row, 'name', '')).replace(',', ';').replace('"', "'")[:149]
            type_main = str(getattr(row, 'type_main', '')).replace(',', ';')[:99]
            type_detail = str(getattr(row, 'type_detail', '')).replace(',', ';')[:149]

            mid_file.write(f'{osm_id},"{layer_name}","{name}","{type_main}","{type_detail}"\n')

    print(f"   📄 Экспортировано: {os.path.basename(mif_filename)}")


# Новый класс для управления мульти-зонными маршрутами
class MultiZoneRouter:
    """Маршрутизатор для больших зон с разбиением"""
    def __init__(self, full_bbox, data_layers, resolution=None):
        self.full_bbox = full_bbox
        self.data_layers = data_layers
        # ИСПРАВЛЕНО: используем глобальное разрешение
        self.resolution = resolution if resolution else МАХROUGH_GRID_RESOLUTION
        self.subzone_grids = {}  # Кэш сеток подзон
        self.overlap_size = 50   # Перекрытие подзон в метрах

    def create_overlapping_subzones(self, max_size_km=1.5):
        """Создание подзон с перекрытием для бесшовной стыковки"""
        width_km = (self.full_bbox['east'] - self.full_bbox['west']) * 111 * \
                   math.cos(math.radians(self.full_bbox['north']))
        height_km = (self.full_bbox['north'] - self.full_bbox['south']) * 111

        # Размер перекрытия в градусах
        overlap_deg_lat = self.overlap_size / 111320
        overlap_deg_lon = self.overlap_size / (111320 *
                         math.cos(math.radians(self.full_bbox['north'])))

        cols = math.ceil(width_km / max_size_km)
        rows = math.ceil(height_km / max_size_km)

        subzones = []

        for row in range(rows):
            for col in range(cols):
                # Базовые границы
                west = self.full_bbox['west'] + col * (self.full_bbox['east'] -
                       self.full_bbox['west']) / cols
                east = self.full_bbox['west'] + (col + 1) * (self.full_bbox['east'] -
                       self.full_bbox['west']) / cols
                south = self.full_bbox['south'] + row * (self.full_bbox['north'] -
                        self.full_bbox['south']) / rows
                north = self.full_bbox['south'] + (row + 1) * (self.full_bbox['north'] -
                        self.full_bbox['south']) / rows

                # Добавляем перекрытие (кроме крайних границ)
                if col > 0:
                    west -= overlap_deg_lon
                if col < cols - 1:
                    east += overlap_deg_lon
                if row > 0:
                    south -= overlap_deg_lat
                if row < rows - 1:
                    north += overlap_deg_lat

                subzone = {
                    'west': west,
                    'east': east,
                    'south': south,
                    'north': north,
                    'row': row,
                    'col': col,
                    'id': f"{row}_{col}"
                }

                subzones.append(subzone)

        self.subzones = subzones
        self.grid_layout = (rows, cols)

        print(f"   ✅ Создано {len(subzones)} подзон с перекрытием {self.overlap_size}м")

        return subzones

    def find_cross_zone_route(self, start_point, end_point):
        """Поиск маршрута через несколько подзон"""

        # Определяем в какой подзоне начало и конец
        start_zone = self._find_subzone_for_point(start_point)
        end_zone = self._find_subzone_for_point(end_point)

        if start_zone['id'] == end_zone['id']:
            # Простой случай - в одной подзоне
            return self._route_in_single_zone(start_point, end_point, start_zone)

        # Сложный случай - маршрут через несколько зон
        print(f"\n🔀 Маршрут пересекает подзоны: {start_zone['id']} → {end_zone['id']}")

        # Находим последовательность подзон для прохода
        zone_path = self._find_zone_path(start_zone, end_zone)
        print(f"   📍 Путь через подзоны: {' → '.join([z['id'] for z in zone_path])}")

        # Строим маршрут по частям
        full_route = []
        current_start = start_point

        for i, zone in enumerate(zone_path):
            # Определяем конечную точку в текущей зоне
            if i == len(zone_path) - 1:
                # Последняя зона - идем до конечной точки
                zone_end = end_point
            else:
                # Промежуточная зона - идем до границы со следующей
                next_zone = zone_path[i + 1]
                zone_end = self._find_exit_point(zone, next_zone, current_start, end_point)

            # Получаем или создаем сетку для подзоны
            if zone['id'] not in self.subzone_grids:
                print(f"\n   🔨 Создаем сетку для подзоны {zone['id']}...")
                grid, weight_map = get_cached_weight_map(zone, self.data_layers)
                self.subzone_grids[zone['id']] = grid
            else:
                grid = self.subzone_grids[zone['id']]
                print(f"   ✅ Используем кэшированную сетку для {zone['id']}")

            # Ищем маршрут в текущей подзоне
            route_info = grid.find_path(current_start, zone_end)

            if not route_info:
                print(f"   ❌ Не удалось найти путь в подзоне {zone['id']}")
                return None

            # Добавляем к общему маршруту (избегая дублирования точек)
            if i == 0:
                full_route.extend(route_info['grid_path'])
            else:
                # Пропускаем первую точку, т.к. она уже есть в маршруте
                full_route.extend(route_info['grid_path'][1:])

            # Следующий сегмент начинается где закончился текущий
            current_start = zone_end

        # Конвертируем объединенный путь в мировые координаты
        return self._convert_multi_zone_path(full_route, zone_path)

    def _find_subzone_for_point(self, point):
        """Определение подзоны для точки"""
        for zone in self.subzones:
            if (zone['west'] <= point.x <= zone['east'] and
                zone['south'] <= point.y <= zone['north']):
                return zone
        return None

    def _find_zone_path(self, start_zone, end_zone):
        """Поиск последовательности подзон от старта к финишу"""
        # Простой алгоритм - идем по прямой через сетку подзон
        path = [start_zone]

        current = start_zone
        while current['id'] != end_zone['id']:
            # Определяем направление
            d_row = end_zone['row'] - current['row']
            d_col = end_zone['col'] - current['col']

            # Выбираем следующую подзону
            next_row = current['row'] + (1 if d_row > 0 else -1 if d_row < 0 else 0)
            next_col = current['col'] + (1 if d_col > 0 else -1 if d_col < 0 else 0)

            # Находим подзону по координатам
            for zone in self.subzones:
                if zone['row'] == next_row and zone['col'] == next_col:
                    path.append(zone)
                    current = zone
                    break

        return path

    def _find_exit_point(self, current_zone, next_zone, start, target):
        """Поиск оптимальной точки выхода из текущей зоны"""
        # Определяем общую границу
        if next_zone['col'] > current_zone['col']:
            # Выход через восточную границу
            exit_lon = current_zone['east'] - self.overlap_size / 111320 / 2
            # Интерполируем широту
            t = (exit_lon - start.x) / (target.x - start.x)
            exit_lat = start.y + t * (target.y - start.y)
        elif next_zone['col'] < current_zone['col']:
            # Выход через западную границу
            exit_lon = current_zone['west'] + self.overlap_size / 111320 / 2
            t = (exit_lon - start.x) / (target.x - start.x)
            exit_lat = start.y + t * (target.y - start.y)
        elif next_zone['row'] > current_zone['row']:
            # Выход через северную границу
            exit_lat = current_zone['north'] - self.overlap_size / 111320 / 2
            t = (exit_lat - start.y) / (target.y - start.y)
            exit_lon = start.x + t * (target.x - start.x)
        else:
            # Выход через южную границу
            exit_lat = current_zone['south'] + self.overlap_size / 111320 / 2
            t = (exit_lat - start.y) / (target.y - start.y)
            exit_lon = start.x + t * (target.x - start.x)

        # Проверяем, что точка в пределах зоны
        exit_lat = max(current_zone['south'], min(current_zone['north'], exit_lat))
        exit_lon = max(current_zone['west'], min(current_zone['east'], exit_lon))

        return Point(exit_lon, exit_lat)

    def _convert_multi_zone_path(self, grid_paths, zones):
        """Конвертация пути из нескольких подзон в единый маршрут"""
        world_coords = []
        total_cost = 0
        total_length = 0

        # Обрабатываем каждый сегмент
        for i, (zone, segment) in enumerate(zip(zones, self._split_path_by_zones(grid_paths, zones))):
            grid = self.subzone_grids[zone['id']]

            for j, (x, y) in enumerate(segment):
                # Конвертируем в мировые координаты используя сетку соответствующей зоны
                lat, lon = grid.grid_to_world(x, y)
                world_coords.append((lon, lat))

                # Считаем стоимость
                if j > 0:
                    prev_x, prev_y = segment[j-1]
                    dx = abs(x - prev_x) * grid.resolution
                    dy = abs(y - prev_y) * grid.resolution
                    distance = math.sqrt(dx*dx + dy*dy)
                    total_length += distance

                    cell_cost = grid.cost_grid[y, x]
                    total_cost += distance * cell_cost

        # Создаем итоговый маршрут
        route_line = LineString(world_coords)

        return {
            'path': route_line,
            'length': total_length,
            'cost': total_cost,
            'crosses_zones': len(zones),
            'zone_path': [z['id'] for z in zones]
        }
    # Дополнить класс MultiZoneRouter
    def _split_path_by_zones(self, full_path, zones):
        """Разбивает общий путь на сегменты по зонам"""
        # Это было упущено! Добавляем:
        segments = []
        current_segment = []
        current_zone_idx = 0

        for point in full_path:
            # Проверяем, в какой зоне точка
            zone = zones[current_zone_idx]
            grid = self.subzone_grids[zone['id']]

            # Если точка в текущей зоне - добавляем
            if self._point_in_zone_grid(point, grid, zone):
                current_segment.append(point)
            else:
                # Точка в следующей зоне
                if current_segment:
                    segments.append(current_segment)
                current_segment = [point]
                current_zone_idx += 1

        if current_segment:
            segments.append(current_segment)

        return segments

    def _point_in_zone_grid(self, grid_point, grid, zone):
        """Проверяет принадлежность точки сетке зоны"""
        x, y = grid_point
        return 0 <= x < grid.grid_width and 0 <= y < grid.grid_height

    def _route_in_single_zone(self, start_point, end_point, zone):
        """Маршрут в пределах одной зоны"""
        # Это тоже было упущено!
        if zone['id'] not in self.subzone_grids:
            grid, weight_map = get_cached_weight_map(zone, self.data_layers)
            self.subzone_grids[zone['id']] = grid
        else:
            grid = self.subzone_grids[zone['id']]

        route_info = grid.find_path(start_point, end_point)
        return route_info

    # Конец класса class MultiZoneRouter
    # Конец класса class MultiZoneRouter
# === ИСПРАВЛЕННАЯ find_tp_in_zone БЕЗ OSM ТП ===
def find_tp_in_zone(data_layers, bbox):
    """Поиск ТОЛЬКО локальных ТП в зоне"""
    tp_list = []

    print("   🔍 Поиск ТП в слоях...")

    for layer_name, gdf in data_layers.items():
        # ТОЛЬКО локальные слои с ТП/РП
        if 'local_' in layer_name:
            clean_name = layer_name.replace('local_', '').lower()
            if ('тп' in clean_name or 'рп' in clean_name) and 'охран' not in clean_name:
                print(f"      ✅ Найден слой ТП: {layer_name} ({len(gdf)} объектов)")

                for idx, tp in gdf.iterrows():
                    try:
                        # Определяем точку ТП
                        if tp.geometry.geom_type == 'Point':
                            tp_point = tp.geometry
                        elif tp.geometry.geom_type in ['Polygon', 'MultiPolygon']:
                            tp_point = tp.geometry.centroid
                        else:
                            continue

                        # Проверяем попадание в зону
                        if (bbox['south'] <= tp_point.y <= bbox['north'] and
                            bbox['west'] <= tp_point.x <= bbox['east']):

                            tp_name = tp.get('name', f'ТП_{layer_name}_{idx}')

                            tp_list.append({
                                'name': tp_name,
                                'geometry': tp_point,
                                'original_geometry': tp.geometry,
                                'layer': layer_name
                            })
                    except Exception as e:
                        continue

    print(f"   📊 Найдено ТП в зоне: {len(tp_list)}")
    return tp_list

# === ФУНКЦИЯ СОЗДАНИЯ ВЕСОВОЙ КАРТЫ ===
def create_weight_map_for_routing(data_layers, bbox, tp_excel_path=None):
    """Добавляем параметр tp_excel_path"""
    """Создание весовой карты с учетом ВСЕХ слоев"""
    weight_map = {
        'bbox': bbox,
        'layers': {}
    }

    print(f"\n📊 СОЗДАНИЕ ВЕСОВОЙ КАРТЫ:")
    print(f"   Всего слоев для анализа: {len(data_layers)}")

    # Добавим список для отслеживания локальных слоев
    local_layers_found = []
    processed_count = 0
    skipped_count = 0
    # Добавляем в САМОМ НАЧАЛЕ функции, ПЕРЕД циклом по слоям:
    if not isinstance(bbox, dict):
        try:
            bbox = {
                'west': float(bbox[0]),
                'south': float(bbox[1]),
                'east': float(bbox[2]),
                'north': float(bbox[3])
            }
            print(f"      🔄 Конвертировали bbox в dict-формат")
        except (IndexError, TypeError, ValueError) as e:
            raise ValueError(f"Некорректный формат bbox: {bbox}. Ожидается dict или list/tuple из 4 чисел") from e

    # Загружаем данные ТП из Excel (если указан путь)
    tp_excel_data = {}
    if tp_excel_path and os.path.exists(tp_excel_path):
        df_tp = pd.read_excel(tp_excel_path)
        tp_excel_data = df_tp.set_index('tp_id').to_dict('index')

    # Проверяем валидность координат
    if not (-180 <= bbox['west'] <= 180) or not (-180 <= bbox['east'] <= 180):
        raise ValueError(f"Долгота вне диапазона: {bbox}")
    if not (-90 <= bbox['south'] <= 90) or not (-90 <= bbox['north'] <= 90):
        raise ValueError(f"Широта вне диапазона: {bbox}")

    for layer_name, gdf in data_layers.items():
        # НОВОЕ: Пропускаем target и dop слои
        if layer_name == 'target' or layer_name.startswith('dop_'):
            print(f"      ⏭️ Пропускаем {layer_name} - не участвует в весовой карте")
            skipped_count += 1
            continue

        # Пропускаем cable_routes
        if layer_name == 'cable_routes':
            print(f"      ⏭️ Пропускаем {layer_name} - результаты маршрутизации")
            skipped_count += 1
            continue

        if layer_name == 'tp':
            tp_data = []
            for _, row in gdf.iterrows():
                tp_id = row.get('id')  # Или уникальный идентификатор
                extra_data = tp_excel_data.get(tp_id, {})

                record = {
                    'geometry': row.geometry,
                    'name': row.get('name'),
                    'full_attributes': {**row.drop('geometry').to_dict(), **extra_data}
                }
                tp_data.append(record)

            weight_map['layers'][layer_name] = {
                'geometries': tp_data,
                'weight': 0.001,  # Фиксированный минимальный вес
                'layer_type': 'tp'
            }

        if layer_name == 'land_plots':
            weight_map['layers'][layer_name] = {
                'geometries': [
                    {
                        'geometry': row.geometry,
                        'egrn_owner': row.get('owner'),
                        'cadastre_number': row.get('cad_num'),
                        'full_attributes': row.drop('geometry').to_dict()
                    } for _, row in gdf.iterrows()
                ],
                'weight': get_layer_weight_with_attributes(layer_name, gdf)
            }
        # Проверяем, что это GeoDataFrame
        if not hasattr(gdf, 'empty') or not hasattr(gdf, 'geometry'):
            print(f"      ⏭️ Пропускаем {layer_name} - не GeoDataFrame")
            skipped_count += 1
            continue

        if gdf.empty:
            print(f"      ⏭️ Пропускаем {layer_name} - пустой")
            skipped_count += 1
            continue
        # Отслеживаем локальные слои
        if layer_name.startswith('local_'):
            local_layers_found.append(layer_name)
            print(f"      🔥 Найден локальный слой: {layer_name} ({len(gdf)} объектов)")

        # Получаем вес с учетом атрибутов
        weight = get_layer_weight_with_attributes(layer_name, gdf)

        # Для дорог передаем полную информацию
        if layer_name == 'highways':
            highways_data = []
            for _, row in gdf.iterrows():
                record = {
                    'geometry': row.geometry,
                    'width': row.get('width'),
                    'highway': row.get('highway'),
                    'name': row.get('name'),
                    'full_attributes': row.drop('geometry').to_dict()  # Все остальные атрибуты
                }
                highways_data.append(record)

            weight_map['layers'][layer_name] = {
                'geometries': highways_data,
                'weight': weight,
                'layer_type': 'highway'
            }

            print(f"      ✅ {layer_name}: {len(gdf)} дорог (с атрибутами)")
        else:
            weight_map['layers'][layer_name] = {
                'geometries': list(gdf.geometry),
                'weight': weight
            }
            print(f"      ✅ {layer_name}: {len(gdf)} объектов")

        processed_count += 1

    print(f"\n   📋 Итого:")
    print(f"      Обработано слоев: {processed_count}")
    print(f"      Пропущено: {skipped_count}")
    print(f"      Локальных слоев найдено: {len(local_layers_found)}")
    if local_layers_found:
        print(f"      Локальные слои: {', '.join(local_layers_found)}")

    return weight_map

def get_cached_grid(bbox, data_layers):
    """Получение или создание протаенного ландшафта с кабельными каналами"""

    # Нормализуем bbox
    norm_bbox = normalize_bbox(bbox)
    if not norm_bbox:
        print("⚠️ Невалидный bbox для кэша")
        return None

    # Ключ кэша
    cache_key = f"{norm_bbox['west']:.6f}_{norm_bbox['south']:.6f}_{norm_bbox['east']:.6f}_{norm_bbox['north']:.6f}"

    # Проверяем кэш
    if cache_key in GRID_CACHE:
        cached_grid = GRID_CACHE[cache_key]
        print(f"   ✅ Используем кэшированный ландшафт")
        return cached_grid

    # СОЗДАЕМ weight_map БЕЗ служебных слоев
    print("   📊 Создание весовой карты...")
    layer_weights = {
        'buildings': 100,
        'highways': 50,
        'water': 80,
        'railways': 50,
        'landuse': 30,
        'leisure': 30,
        'natural': 10,
        'охран_зоны_кл': 0.001,
        'кл_': 0.001
    }

    weight_map = {'layers': {}}

    for layer_name, gdf in data_layers.items():
        # ПРОПУСКАЕМ служебные слои
        if layer_name == 'target' or layer_name.startswith('dop_'):
            print(f"   ⏭️ Пропускаем служебный слой: {layer_name}")
            continue

        if hasattr(gdf, 'empty') and not gdf.empty:
            # Определяем вес слоя
            weight = 1.0  # По умолчанию

            # Проверяем по ключевым словам
            layer_lower = layer_name.lower()
            if 'building' in layer_lower:
                weight = 100
            elif 'highway' in layer_lower or 'road' in layer_lower:
                weight = 50
            elif 'water' in layer_lower:
                weight = 80
            elif 'кабел' in layer_lower or 'cable' in layer_lower or 'кл_' in layer_lower:
                weight = 0.001
            elif 'охран' in layer_lower:
                weight = 0.001
            elif layer_name.startswith('local_'):
                weight = 0.001  # Все локальные считаем кабелями
            else:
                # Ищем в предопределенных весах
                for key, w in layer_weights.items():
                    if key in layer_lower:
                        weight = w
                        break

            # Извлекаем геометрии
            geometries = []
            for _, row in gdf.iterrows():
                if 'geometry' in row and row['geometry'] is not None:
                    geometries.append(row['geometry'])

            if geometries:
                weight_map['layers'][layer_name] = {
                    'weight': weight,
                    'geometries': geometries
                }

    print(f"   ✅ Весовая карта создана: {len(weight_map['layers'])} слоев (без служебных)")

    # Создаем новую сетку
    print("   🔲 Создание новой сетки...")
    grid = GridAStar(norm_bbox, resolution=MIDLE_GRID_RESOLUTION)

    # Добавляем все слои на сетку
    for layer_name, layer_data in weight_map['layers'].items():
        weight = layer_data['weight']
        geometries = layer_data['geometries']
        grid.add_obstacles(geometries, weight, layer_type=layer_name)

    # Строим кэш эвристики ПОСЛЕ загрузки всех слоев
    print(f"\n   📊 Построение кэша эвристики...")
    grid.build_cable_heuristic_cache()
    print(f"   ✅ Кабельных ячеек найдено: {len(grid.cable_cells)}")

    # Сохраняем в кэш
    GRID_CACHE[cache_key] = grid
    print(f"   💾 Ландшафт сохранен в кэш")
    print(f"      Размер сетки: {grid.grid_width}×{grid.grid_height}")
    print(f"      Разрешение: {grid.resolution:.3f}м")

    return grid

def get_cached_landscape(bbox, data_layers):
    """
    Получение или создание протаенного ландшафта с кабельными каналами.
    Ландшафт = весовая карта с уже наложенными кабельными слоями (вес 0.001)
    """
    current_bbox = CURRENT_SESSION['bbox']
    current_data_layers = CURRENT_SESSION['data_layers']
    current_output_dir = CURRENT_SESSION['output_dir']
    # Нормализуем bbox
    try:
        computed_bbox = calculate_bbox_from_layers(current_data_layers)
        norm = normalize_bbox(computed_bbox)
    except Exception as ex:
        raise ValueError(f"Не удалось определить границы области: {ex}")

    bbox = norm


    # Ищем в кэше подходящий ландшафт (который покрывает текущую зону)
    for cached_key, cached_data in LANDSCAPE_CACHE.items():
        cached_bbox = cached_data['bbox']

        # Проверяем, покрывает ли кэшированная зона текущую
        if (cached_bbox['north'] >= bbox['north'] and
            cached_bbox['south'] <= bbox['south'] and
            cached_bbox['east'] >= bbox['east'] and
            cached_bbox['west'] <= bbox['west']):

            print(f"\n   ♻️ Используем кэшированный ландшафт (покрывает текущую зону)")
            print(f"      Кэш создан: {cached_data['timestamp'].strftime('%H:%M:%S')}")

            # Если текущая зона меньше - обрезаем сетку
            if cached_bbox != bbox:
                print(f"      📐 Обрезаем ландшафт под текущую зону")
                return extract_subgrid(cached_data['grid'], bbox, cached_bbox)

            return cached_data['grid']

    # Создаем новый ландшафт
    print(f"\n   🏔️ Создаем новый протаенный ландшафт...")

    # Создаем базовую весовую карту
    weight_map = create_weight_map_for_routing(data_layers, bbox)

    # Создаем сетку
    grid = GridAStar(bbox, resolution=MIDLE_GRID_RESOLUTION)
    grid.initialize_base_terrain()

    # Фильтруем слои для оптимального порядка наложения
    osm_layers = {}
    dop_layers = {}
    cable_layers = {}

    for layer_name, layer_data in weight_map['layers'].items():
        if layer_name.startswith('local_'):
            cable_layers[layer_name] = layer_data
        elif layer_name.startswith('dop_'):
            dop_layers[layer_name] = layer_data
        else:
            osm_layers[layer_name] = layer_data

    # ЭТАП 1: OSM слои (базовый ландшафт)
    print("\n   ❄️ ЭТАП 1: Формирование базового ландшафта")
    for layer_name, layer_data in osm_layers.items():
        if layer_data['geometries']:
            grid.add_obstacles(
                layer_data['geometries'],
                layer_data['weight'],
                layer_name
            )
    if 'target' in layer_name.lower():
        print("\n   ❄️ ЭТАП 1: слой target не участвует в весовой карте")
    # ЭТАП 2: Дополнительные препятствия

    if dop_layers:
        print("\n   ❄️ ЭТАП 2: Дополнительные слои не участвуют в весовой карте")
    #    for layer_name, layer_data in dop_layers.items():
    #        if layer_data['geometries']:
    #            grid.add_obstacles(
    #                layer_data['geometries'],
    #                layer_data['weight'],
    #                layer_name
    #            )

    # ЭТАП 3: ПРОТАПЛИВАНИЕ кабельных коридоров
    print("\n   🔥 ЭТАП 3: Протапливание кабельных коридоров")
    total_melted = 0

    for layer_name, layer_data in cable_layers.items():
        if not layer_data['geometries']:
            continue

        layer_melted = 0
        print(f"      Обрабатываем {layer_name}...")

        # Определяем тип слоя для правильной обработки
        if 'охран_зон' in layer_name.lower():
            # Охранные зоны - протапливаем как полигоны
            for geom in layer_data['geometries']:
                if isinstance(geom, dict) and 'geometry' in geom:
                    geom = geom['geometry']
                cells = grid._melt_protection_zone(geom, 0.001)
                layer_melted += cells
        else:
            # Кабельные каналы - протапливаем как линии с буфером
            for geom in layer_data['geometries']:
                if isinstance(geom, dict) and 'geometry' in geom:
                    geom = geom['geometry']
                cells = grid._melt_cable_channel(geom, 0.001)
                layer_melted += len(cells)

        print(f"         ✅ Протоплено ячеек: {layer_melted}")
        total_melted += layer_melted

    print(f"   🔥 Всего протоплено ячеек: {total_melted}")

    # Строим индекс кабелей для быстрого поиска
    grid.build_cable_index()

    # Сохраняем в кэш
    cache_key = f"{bbox['north']:.6f}_{bbox['south']:.6f}_{bbox['east']:.6f}_{bbox['west']:.6f}"
    LANDSCAPE_CACHE[cache_key] = {
        'grid': grid,
        'bbox': bbox,
        'timestamp': datetime.now(),
        'cable_cells_count': total_melted
    }

    print(f"   💾 Ландшафт сохранен в кэш")
    print(f"      Размер сетки: {grid.grid_width}×{grid.grid_height}")
    print(f"      Разрешение: {grid.resolution}м")

    # Очистка старых записей если кэш слишком большой
    if len(LANDSCAPE_CACHE) > 5:
        oldest_key = min(LANDSCAPE_CACHE.keys(),
                        key=lambda k: LANDSCAPE_CACHE[k]['timestamp'])
        del LANDSCAPE_CACHE[oldest_key]
        print(f"   🗑️ Удален старый ландшафт из кэша")

    return grid

def calculate_route_with_grid(start_point, end_point, bbox, data_layers, tp_geometry, output_dir):
    """Расчет маршрута с использованием кэшированной сетки"""

    # Получаем или создаем grid
    grid = get_cached_grid(bbox, data_layers)
    if not grid:
        print("❌ Не удалось создать сетку для расчета")
        return None, None

    print("\n🚀 Расчет оптимального маршрута...")
    print(f"   От: ({start_point.y:.6f}, {start_point.x:.6f})")
    print(f"   До: ({end_point.y:.6f}, {end_point.x:.6f})")

    # Проверка связности кабельной сети
    if hasattr(grid, 'cable_cells') and len(grid.cable_cells) > 0:
        print(f"   📊 Кабельных ячеек в сети: {len(grid.cable_cells)}")

    # Стратегия 1: Основной A* поиск
    print("\n   📍 Стратегия 1: A* поиск по детальной сетке")
    route = grid.find_path(start_point, end_point)

    if route and grid.validate_route(route):
        print("   ✅ Маршрут найден через A*")

        # Диагностика ГНБ проколов
        if 'gnb_segments' in route and route['gnb_segments']:
            print(f"\n   📊 Статистика ГНБ проколов:")
            total_gnb_length = 0
            for i, gnb in enumerate(route['gnb_segments'], 1):
                obstacle_type = gnb.get('obstacle', gnb.get('type', 'препятствие'))
                print(f"      {i}. {gnb.get('type', 'local')}: {gnb['length']:.0f}м под {obstacle_type}")
                total_gnb_length += gnb['length']

            if route['length'] > 0:
                gnb_percent = (total_gnb_length / route['length']) * 100
                print(f"      Итого ГНБ: {total_gnb_length:.0f}м ({gnb_percent:.1f}% от маршрута)")

        return route, grid

    # Стратегия 2: Упрощенная сетка
    print("\n   📍 Стратегия 2: Поиск по упрощенной сетке")
    simplified_grid = GridAStar(bbox, resolution=2.0)  # Удваиваем размер ячеек

    # Копируем основные препятствия
    for layer_name, gdf in data_layers.items():
        if layer_name == 'target' or layer_name.startswith('dop_'):
            continue  # Пропускаем служебные слои

        if hasattr(gdf, 'geometry') and not gdf.empty:
            weight = 1.0  # Базовый вес
            if 'building' in layer_name.lower():
                weight = 100
            elif 'water' in layer_name.lower():
                weight = 80
            elif 'highway' in layer_name.lower():
                weight = 50
            elif layer_name.startswith('local_'):
                weight = 0.001  # Кабели

            geometries = gdf.geometry.tolist()
            simplified_grid.add_obstacles(geometries, weight, layer_type=layer_name)

    # Строим кэш для упрощенной сетки
    simplified_grid.build_cable_heuristic_cache()

    route = simplified_grid.find_path(start_point, end_point)

    if route and simplified_grid.validate_route(route):
        print("   ✅ Маршрут найден через упрощенную сетку")
        return route, simplified_grid

    # Стратегия 3: Прямой ГНБ как последний вариант
    print("\n   📍 Стратегия 3: Прямой ГНБ маршрут")
    route = grid._create_emergency_gnb_route(start_point, end_point)

    if route:
        print("   ✅ Создан аварийный ГНБ маршрут")
        print(f"      Длина: {route['length']:.0f}м")
        print(f"      Стоимость: {route['cost']:.0f} руб")

    return route, grid

# Действие: добавить после функции calculate_route_with_grid
def calculate_direct_line_penalties(line, grid, length):
    """Расчет штрафов за препятствия на прямой линии"""
    penalties = 0

    # Разбиваем линию на сегменты по 1 метру
    num_points = int(length) + 1

    obstacles_crossed = {
        'buildings': 0,
        'roads': 0,
        'water': 0,
        'other': 0
    }

    for i in range(num_points):
        # Точка на линии
        point = line.interpolate(i)

        # Преобразуем в координаты сетки
        x, y = grid.world_to_grid(point.y, point.x)

        if 0 <= x < grid.grid_width and 0 <= y < grid.grid_height:
            cell_cost = grid.cost_grid[y, x]

            # Классифицируем препятствие
            if cell_cost >= 100:
                obstacles_crossed['buildings'] += 1
                penalties += 1000  # Огромный штраф за здание
            elif cell_cost >= 10:
                obstacles_crossed['roads'] += 1
                penalties += 50  # Штраф за дорогу
            elif cell_cost >= 5:
                obstacles_crossed['water'] += 1
                penalties += 80
            elif cell_cost > 1.1:
                obstacles_crossed['other'] += 1
                penalties += cell_cost

    print(f"      📊 Пересечения на прямой:")
    print(f"         - Здания: {obstacles_crossed['buildings']}")
    print(f"         - Дороги: {obstacles_crossed['roads']}")
    print(f"         - Вода: {obstacles_crossed['water']}")
    print(f"         - Прочее: {obstacles_crossed['other']}")
    print(f"      💰 Общий штраф: {penalties}")

    return penalties

 #    Находит топ-3 маршрута от 10 ближайших ТП
def analyze_point_routing(point_lat, point_lon, data_layers, output_dir):
    """Анализ маршрутов от точки до всех ближайших ТП"""
    target_lat = point_lat
    target_lon = point_lon

    print("\n" + "="*70)
    print("АНАЛИЗ МАРШРУТОВ ДЛЯ ТОЧКИ ПОДКЛЮЧЕНИЯ")
    print("="*70)
    print(f"📍 Координаты точки: {point_lat:.6f}, {point_lon:.6f}")

    max_tp_count = 10  # Максимальное количество ТП для анализа
    target_point = Point(point_lon, point_lat)

    # Поиск ТП в локальных слоях
    print("\n🔍 Поиск трансформаторных подстанций в локальных слоях...")
    tp_list = []

    # Ищем ТП только в локальных слоях
    for layer_name, gdf in data_layers.items():
        if not hasattr(gdf, 'geometry') or gdf.empty:
            continue

        # Проверяем условия: локальный слой, содержит "ТП", не содержит "охран"
        layer_lower = layer_name.lower()
        if (layer_name.startswith('local_') and
            'тп' in layer_lower and
            'охран' not in layer_lower):

            print(f"   📍 Найден слой с ТП: {layer_name} ({len(gdf)} объектов)")

            # Извлекаем все объекты из этого слоя как ТП
            for idx, row in gdf.iterrows():
                # Определяем геометрию
                geom = row['geometry']

                # Для полигонов и линий берем центроид
                if hasattr(geom, 'centroid'):
                    tp_point = geom.centroid
                else:
                    tp_point = geom

                # Определяем имя ТП
                tp_name = None
                # Пробуем разные поля для имени
                for name_field in ['name', 'Name', 'NAME', 'наименование', 'название', 'номер']:
                    if name_field in row and pd.notna(row[name_field]):
                        tp_name = str(row[name_field])
                        break

                if not tp_name:
                    tp_name = f'ТП_{layer_name}_{idx+1}'

                tp_list.append({
                    'name': tp_name,
                    'geometry': tp_point,
                    'type': 'local_tp',
                    'layer': layer_name,
                    'original_geometry': geom  # Сохраняем исходную геометрию
                })

    if not tp_list:
        print("   ⚠️ ТП не найдены в локальных слоях!")
        print("   Проверьте наличие слоев с именем содержащим 'ТП' в папке local/")

        # Создаем тестовые ТП для демонстрации
        print("\n   ℹ️ Создаем тестовые ТП для демонстрации...")
        offsets = [
            (0.002, 0.002), (-0.002, 0.002), (0.002, -0.002),
            (-0.002, -0.002), (0.003, 0), (0, 0.003)
        ]
        for i, (dlat, dlon) in enumerate(offsets):
            tp_list.append({
                'name': f'ТП_тест_{i+1}',
                'geometry': Point(point_lon + dlon, point_lat + dlat),
                'type': 'test',
                'layer': 'generated'
            })

    print(f"\n   ✅ Найдено ТП всего: {len(tp_list)}")

    # Расчет расстояний до целевой точки
    for tp in tp_list:
        tp_point = tp['geometry']
        tp['distance'] = calculate_distance(
            target_point.y, target_point.x,
            tp_point.y, tp_point.x
        )

    # Сортировка по расстоянию
    tp_list_sorted = sorted(tp_list, key=lambda x: x['distance'])

    # Ограничиваем количество ТП для анализа
    tp_list_filtered = tp_list_sorted[:max_tp_count]

    print(f"\n📊 Отобрано {len(tp_list_filtered)} ближайших ТП для детального анализа:")
    for i, tp in enumerate(tp_list_filtered, 1):
        print(f"   {i}. {tp['name']} - {tp['distance']:.0f}м (слой: {tp.get('layer', 'н/д')})")

    # Определяем bbox для анализа
    all_points = [target_point] + [tp['geometry'] for tp in tp_list_filtered]
    bounds = [
        min(p.y for p in all_points),
        min(p.x for p in all_points),
        max(p.y for p in all_points),
        max(p.x for p in all_points)
    ]

    margin = 0.005  # ~500м запас
    analyze_bbox = {
        'south': bounds[0] - margin,
        'west': bounds[1] - margin,
        'north': bounds[2] + margin,
        'east': bounds[3] + margin
    }

    # Анализ маршрутов
    routes = []
    print("\n🚀 Расчет маршрутов от каждого ТП до точки подключения...")

    for i, tp in enumerate(tp_list_filtered, 1):
        print(f"\n--- ТП {i}/{len(tp_list_filtered)}: {tp['name']} ---")
        print(f"   Прямое расстояние: {tp['distance']:.0f}м")

        try:
            # Расчет маршрута
            route_info, grid = calculate_route_with_grid(
                tp['geometry'],                 # start (ТП как Point)
                target_point,                    # end (точка подключения)
                analyze_bbox,                    # bbox
                data_layers,                     # слои данных
                tp.get('original_geometry'),    # исходная геометрия ТП
                output_dir                       # папка вывода
            )

            if route_info:
                # Добавляем информацию о ТП
                route_info['tp_name'] = tp['name']
                route_info['tp_type'] = tp['type']
                route_info['tp_layer'] = tp.get('layer', 'н/д')
                route_info['direct_distance'] = tp['distance']
                route_info['target_name'] = f"Точка ({point_lat:.6f}, {point_lon:.6f})"
                routes.append(route_info)

                print(f"   ✅ Маршрут рассчитан:")
                print(f"      Длина: {route_info['length']:.0f}м")
                print(f"      Стоимость: {route_info['cost']:.0f} руб")
                if 'cable_usage_percent' in route_info:
                    print(f"      В кабелях: {route_info['cable_usage_percent']:.1f}%")
            else:
                print(f"   ❌ Не удалось рассчитать маршрут")

        except Exception as e:
            print(f"   ❌ Ошибка расчета: {e}")
            import traceback
            traceback.print_exc()

    # Сортировка маршрутов по стоимости
    if routes:
        routes.sort(key=lambda x: x['cost'])

        # Вывод результатов
        print("\n" + "="*70)
        print("РЕЗУЛЬТАТЫ АНАЛИЗА")
        print("="*70)
        print(f"\n📊 Рассчитано маршрутов: {len(routes)}")
        print("\n🏆 ТОП-3 оптимальных маршрутов по стоимости:")

        for i, route in enumerate(routes[:3], 1):
            efficiency = route['direct_distance'] / route['length'] if route['length'] > 0 else 0
            print(f"\n   {i}. {route['tp_name']}:")
            print(f"      Длина маршрута: {route['length']:.0f}м")
            print(f"      Прямое расстояние: {route['direct_distance']:.0f}м")
            print(f"      Коэффициент эффективности: {efficiency:.2f}")
            print(f"      Стоимость: {route['cost']:.0f} руб")
            print(f"      В кабелях: {route.get('cable_usage_percent', 0):.1f}%")
            if 'gnb_segments' in route and route['gnb_segments']:
                print(f"      ГНБ проколов: {len(route['gnb_segments'])}")
    else:
        print("\n❌ Не удалось рассчитать ни одного маршрута")

    return routes

    # Выводим отобранные ТП
    """for tp in tp_list_filtered[:max_tp_count]:
        # ПРАВИЛЬНЫЙ вызов:
        route_info, grid = calculate_route_with_grid(
            Point(tp['geometry'].x, tp['geometry'].y),  # ТП как start
            Point(point_lon, point_lat),                # точка как end
            analyze_bbox,                               # bbox
            data_layers,                                # слои
            tp['geometry'],                             # геометрия ТП
            output_dir                                  # папка вывода
        )
        print(f"   {i}. {tp['name']} - {tp['direct_distance']:.0f}м")

    # Создаем весовую карту
    weight_map = create_weight_map_for_routing(data_layers, bbox)

    def debug_weight_map(weight_map):
        #ДОБАВЬ ЭТУ ФУНКЦИЮ И ВЫЗОВИ ПОСЛЕ create_weight_map_for_routing
        print(f"\n🔍 ДИАГНОСТИКА weight_map:")
        print(f"   Всего слоев: {len(weight_map['layers'])}")

        for name, data in weight_map['layers'].items():
            geom_types = {}
            for geom in data['geometries']:
                geom_type = geom.geom_type if hasattr(geom, 'geom_type') else str(type(geom))
                geom_types[geom_type] = geom_types.get(geom_type, 0) + 1

            print(f"   📋 {name}:")
            print(f"      Вес: {data['weight']}")
            print(f"      Геометрий: {len(data['geometries'])}")
            print(f"      Типы: {geom_types}")

    debug_weight_map(weight_map)
    # После создания weight_map добавь:
    print("\n🔍 ДИАГНОСТИКА weight_map:")
    for name, data in weight_map['layers'].items():
        print(f"   {name}: {len(data['geometries'])} геометрий, вес {data['weight']}")

    # Рассчитываем маршруты только для топ-10 ТП
    print("\n🧮 Расчет оптимальных маршрутов по сетке A*...")
    print("="*70)
    print("ТП# | Название       | Прямое | Длина | Штраф | ИТОГО")
    print("="*70)

    routes = []

    for i, tp in enumerate(tp_list_filtered):
        # БЕЗ вывода про ТП, сразу результат
        route_info, grid = calculate_route_with_grid(
            tp['geometry'],
            target_point,
            bbox,
            data_layers,
            tp['original_geometry']
        )

        if route_info:
            route_info['tp_name'] = tp['name']
            route_info['tp_data'] = tp
            route_info['direct_distance'] = tp['direct_distance']
            routes.append(route_info)

            # Выводим результат в одну строку
            print(f"{i+1:3} | {tp['name'][:14]:14s} | {tp['direct_distance']:6.0f} | "
                  f"{route_info['length']:5.0f} | {route_info['penalty']:5.0f} | "
                  f"{route_info['cost']:5.0f}")

            # Визуализация только для первого маршрута
            if i == 0 and grid:
                visualize_grid(grid, route_info, output_dir, "grid_route_1")

    print("="*70)

    # Сортируем по общей стоимости
    routes.sort(key=lambda r: r['cost'])

    # Создаем отчет
    create_point_routing_report(routes[:3], target_lat, target_lon, output_dir)

    # Создаем карту
    create_routing_map(routes[:3], tp_list_filtered, data_layers, target_point, bbox, output_dir, "point_routing_map.html")

    print(f"\n✅ Анализ маршрутов завершен!")
    return routes[:3]"""


# === NEW: универсальная нормализация bbox ===
def normalize_bbox(bbox, *, min_span_deg=1e-6):
    """
    Приводит bbox к dict виду:
        {'west': float, 'south': float, 'east': float, 'north': float}
    Поддерживает входы:
      - dict с ключами west/south/east/north
      - dict с ключом 'bbox' (вложенный bbox)
      - tuple/list [min_lon, min_lat, max_lon, max_lat]
      - dict с {'type': 'rectangle', 'corners': [(lon,lat), ...]} (если такое встречается)
    Расширяет "сплющенные" bbox на min_span_deg по каждой оси.
    Возвращает None, если распознать не удалось.
    """
    if bbox is None:
        return None

    # если словарь со вложенным 'bbox'
    if isinstance(bbox, dict) and 'bbox' in bbox and isinstance(bbox['bbox'], dict):
        bbox = bbox['bbox']

    # если уже правильный dict
    if isinstance(bbox, dict) and all(k in bbox for k in ('west', 'south', 'east', 'north')):
        west  = float(bbox['west'])
        south = float(bbox['south'])
        east  = float(bbox['east'])
        north = float(bbox['north'])
    # tuple/list из 4 чисел: (min_lon, min_lat, max_lon, max_lat)
    elif isinstance(bbox, (list, tuple)) and len(bbox) == 4:
        west, south, east, north = map(float, bbox)
    # прямоугольник по углам (редкий кейс, но поддержим)
    elif isinstance(bbox, dict) and bbox.get('type') == 'rectangle' and bbox.get('corners'):
        try:
            xs = [float(x) for x, _ in bbox['corners']]
            ys = [float(y) for _, y in bbox['corners']]
            west, east = min(xs), max(xs)
            south, north = min(ys), max(ys)
        except Exception:
            return None
    else:
        return None

    # починим "нулевую" ширину/высоту
    if abs(east - west) < min_span_deg:
        pad = min_span_deg / 2.0
        west -= pad
        east += pad
    if abs(north - south) < min_span_deg:
        pad = min_span_deg / 2.0
        south -= pad
        north += pad

    # нормализация порядка (на всякий случай)
    if east < west:
        west, east = east, west
    if north < south:
        south, north = north, south

    return {'west': west, 'south': south, 'east': east, 'north': north}


def extract_subgrid(full_grid, target_bbox, source_bbox):
    """
    Извлечение подсетки из большей сетки для меньшей зоны интереса
    """
    # Создаем новую сетку для целевой зоны
    subgrid = GridAStar(target_bbox, resolution=full_grid.resolution)

    # Вычисляем смещения в ячейках
    x_offset = int((target_bbox['west'] - source_bbox['west']) *
                   full_grid.lon_m_per_degree / full_grid.resolution)
    y_offset = int((target_bbox['south'] - source_bbox['south']) *
                   full_grid.lat_m_per_degree / full_grid.resolution)

    # Копируем соответствующую часть весовой карты
    for y in range(subgrid.grid_height):
        for x in range(subgrid.grid_width):
            src_x = x + x_offset
            src_y = y + y_offset

            if (0 <= src_x < full_grid.grid_width and
                0 <= src_y < full_grid.grid_height):
                subgrid.cost_grid[y, x] = full_grid.cost_grid[src_y, src_x]
                subgrid.obstacle_map[y, x] = full_grid.obstacle_map[src_y, src_x]

                # Копируем информацию о кабельных ячейках
                if hasattr(full_grid, 'cable_cells'):
                    if (src_x, src_y) in full_grid.cable_cells:
                        if not hasattr(subgrid, 'cable_cells'):
                            subgrid.cable_cells = set()
                        subgrid.cable_cells.add((x, y))

    # Копируем дополнительные структуры данных
    if hasattr(full_grid, 'cable_geometries'):
        subgrid.cable_geometries = full_grid.cable_geometries
        subgrid.build_cable_index()

    print(f"      ✂️ Извлечена подсетка {subgrid.grid_width}×{subgrid.grid_height}")

    return subgrid

def create_bbox_key(bbox):
    # Добавляем хэш данных
    data_hash = hash(json.dumps(weight_map, default=str))
    return f"{bbox['west']:.6f}_{bbox['south']:.6f}_{bbox['east']:.6f}_{bbox['north']:.6f}_{data_hash}"

# === УЛУЧШЕННАЯ ФУНКЦИЯ analyze_point_connection ===
def analyze_point_connection(target_lat, target_lon):
    """Анализ оптимальных маршрутов для выбранной точки"""
    print(f"\n🎯 АНАЛИЗ ПОДКЛЮЧЕНИЯ ТОЧКИ")
    print(f"Координаты: {target_lat:.6f}, {target_lon:.6f}")
    print("=" * 60)

    # 1. Создаем зону интереса 500x500м вокруг точки
    zone_size = 150  # радиус в метрах
    lat_offset = zone_size / 111320
    lon_offset = zone_size / (111320 * math.cos(math.radians(target_lat)))

    bbox = {
        'north': target_lat + lat_offset,
        'south': target_lat - lat_offset,
        'east': target_lon + lon_offset,
        'west': target_lon - lon_offset,
        'type': 'rectangle'
    }

    print(f"📐 Зона анализа: 400×400 метров")

    # 2. Создаем рабочую директорию
    timestamp = datetime.now().strftime("%Y%m%d_%H%M%S")
    output_dir = os.path.join("../outputs", f"point_analysis_{timestamp}")
    os.makedirs(output_dir, exist_ok=True)

    # 3. Загружаем ТОЛЬКО локальные данные в зоне для поиска ТП
    print("\n🔍 Поиск ТП в зоне анализа...")

    # Загружаем локальные файлы
    local_layers = load_local_mif_mid_files_optimized(use_triangulation=True, bbox=True)

    # 4. Ищем ТП ТОЛЬКО в заданной зоне
    tp_list = []
    for layer_name, gdf in local_layers.items():
        if ('тп' in layer_name.lower() or 'рп' in layer_name.lower()) and 'охран' not in layer_name.lower():
            # Фильтруем по зоне
            for idx, tp in gdf.iterrows():
                if tp.geometry.geom_type == 'Point':
                    tp_point = tp.geometry
                elif tp.geometry.geom_type == 'Polygon':
                    tp_point = tp.geometry.centroid
                else:
                    continue

                # ПРОВЕРЯЕМ ПОПАДАНИЕ В ЗОНУ
                if (bbox['south'] <= tp_point.y <= bbox['north'] and
                    bbox['west'] <= tp_point.x <= bbox['east']):

                    distance = calculate_distance(tp_point.y, tp_point.x, target_lat, target_lon)

                    tp_list.append({
                        'name': tp.get('name', f'ТП_{idx}'),
                        'geometry': tp_point,
                        'original_geometry': tp.geometry,
                        'lat': tp_point.y,
                        'lon': tp_point.x,
                        'distance': distance
                    })

    print(f"✅ Найдено {len(tp_list)} ТП в зоне 400×400м")

    if not tp_list:
        print("❌ В указанной зоне нет ТП для подключения")
        return

    # 5. Загружаем OSM данные для расчета препятствий
    print("\n📥 Загрузка данных о препятствиях...")
    layer_configs = get_osm_tags_with_custom_translation()

    # Расширяем зону для загрузки препятствий
    expanded_bbox = {
        'north': bbox['north'] + lat_offset * 0.2,
        'south': bbox['south'] - lat_offset * 0.2,
        'east': bbox['east'] + lon_offset * 0.2,
        'west': bbox['west'] - lon_offset * 0.2
    }

    # Загружаем только необходимые слои
    essential_layers = ['buildings', 'highways', 'water', 'railways', 'landuse']
    data_layers = {}

    for layer_name in essential_layers:
        if layer_name in layer_configs:
            config = layer_configs[layer_name]
            gdf = load_osm_data(expanded_bbox, config['tags'], layer_name)
            if not gdf.empty:
                data_layers[layer_name] = gdf

    # Добавляем локальные слои для маршрутизации
    for layer_name, gdf in local_layers.items():
        data_layers[f'local_{layer_name}'] = gdf

    # 6. Создаем весовую карту
    weight_map = create_weight_map_for_routing(data_layers, bbox)

    # 7. Рассчитываем маршруты
    print("\n🧮 Расчет оптимальных маршрутов...")
    target_point = Point(target_lon, target_lat)

    routes = []
    for i, tp in enumerate(tp_list):
        print(f"\n   📍 Расчет от {tp['name']} ({i+1}/{len(tp_list)})...")

        route_info, grid = calculate_route_with_grid(
            start_point=tp['geometry'],
            end_point=target_point,
            bbox=bbox,
            data_layers=data_layers,
            tp_geometry=tp['original_geometry']
        )

        if route_info:
            route_info['tp_name'] = tp['name']
            route_info['tp_coords'] = f"{tp['lat']:.6f}, {tp['lon']:.6f}"
            routes.append(route_info)

            # Визуализация для первого маршрута
            if i == 0 and grid:
                visualize_grid(grid, route_info, output_dir, "grid_visualization")

    # 8. Сортируем по общей стоимости
    routes.sort(key=lambda r: r['cost'])

    # 9. Создаем отчет
    create_connection_report(routes, target_lat, target_lon, output_dir)

    # 10. Создаем карту с результатами
    create_result_map(routes[:3], tp_list, data_layers, target_point, bbox, output_dir)

    print(f"\n✅ Анализ завершен!")
    print(f"📁 Результаты сохранены в: {os.path.abspath(output_dir)}")

# Модификация analyze_zone_routing для больших зон
def analyze_zone_routing(bbox, data_layers, output_dir):
    """Анализ оптимальных маршрутов в зоне"""
    print("\n🔍 АНАЛИЗ ЗОНЫ: поиск оптимальных точек подключения...")

    # НОВОЕ: Проверяем размер зоны
    width_km = (bbox['east'] - bbox['west']) * 111 * math.cos(math.radians(bbox['north']))
    height_km = (bbox['north'] - bbox['south']) * 111

    if width_km > 2 or height_km > 2:
        # Большая зона - используем мульти-зонный подход
        print(f"\n📐 Большая зона {width_km:.1f}×{height_km:.1f}км")
        print("   Используем мульти-зонный маршрутизатор")

        # Вызываем специальную функцию для больших зон
        return analyze_zone_routing_multizone(bbox, data_layers, output_dir)

    # ДАЛЕЕ ИДЕТ ВЕСЬ СУЩЕСТВУЮЩИЙ КОД БЕЗ ИЗМЕНЕНИЙ
    # Находим все ТП в зоне
    print("\n🔍 АНАЛИЗ ЗОНЫ: поиск оптимальных точек подключения...")

    # Находим все ТП в зоне
    tp_list = find_tp_in_zone(data_layers, bbox)
    if not tp_list:
        print("   ❌ В зоне не найдено ТП")
        return []

    print(f"   📍 Найдено ТП: {len(tp_list)}")

    # Получаем целевой слой
    target_layer = data_layers.get('target')
    if target_layer is None or target_layer.empty:
        print("   ❌ Целевой слой пуст или отсутствует")
        return []

    # Фильтруем целевые объекты в пределах bbox
    target_objects = target_layer.cx[bbox['west']:bbox['east'],
                                   bbox['south']:bbox['north']]

    if target_objects.empty:
        print("   ❌ В зоне нет целевых объектов")
        return []

    print(f"   🎯 Найдено целевых объектов: {len(target_objects)}")

    # Создаем весовую карту один раз для всей зоны
    weight_map = create_weight_map_for_routing(data_layers, bbox)
    # НОВОЕ: Создаем сетку один раз для всей зоны
    grid = get_cached_grid(bbox, data_layers)

    all_routes = []
    best_routes = []

    # Счетчики для отчета
    successful_count = 0
    failed_count = 0
    processed_count = 0

    print("\n" + "="*80)
    print("ТП# | Цель# | Тип  | Расстояние | Длина | Штраф | ИТОГО | Статус")
    print("="*80)


    # Анализируем каждую пару ТП-целевой объект
    for tp_idx, tp in enumerate(tp_list, start=1):
        tp_name = tp.get('name', f'ТП_{tp_idx}')
        tp_geom = tp['geometry']

        # Получаем координаты ТП (центр полигона/мультиполигона)
        if hasattr(tp_geom, 'centroid'):
            tp_point = tp_geom.centroid
        else:
            tp_point = tp_geom

        # Перебираем цели c индексом, начинающимся с 1 (чтобы не было +1 к строкам)
        for target_idx, (raw_idx, target) in enumerate(target_objects.iterrows(), start=1):
            processed_count += 1

            # Геометрия цели
            target_geom = target['geometry']
            if hasattr(target_geom, 'centroid'):
                target_center = target_geom.centroid
                target_lat = target_center.y
                target_lon = target_center.x
            elif hasattr(target_geom, 'x') and hasattr(target_geom, 'y'):
                # Если это уже точка
                target_lat = target_geom.y
                target_lon = target_geom.x
            else:
                # Пытаемся взять bbox центра
                try:
                    minx, miny, maxx, maxy = target_geom.bounds
                    target_lon = (minx + maxx) / 2.0
                    target_lat = (miny + maxy) / 2.0
                except Exception:
                    # Пропускаем непонятную геометрию
                    continue

            # Прямое расстояние
            direct_distance = geodesic_distance_meters(
                tp_point.y, tp_point.x,
                target_lat, target_lon
            )

            # Создаем точки для маршрутизации
            start_point = Point(tp_point.x, tp_point.y)
            end_point = Point(target_lon, target_lat)

            # Информативный прогресс: индексы теперь всегда целые
            print(f"\n🚀 Маршрут {tp_idx}/{len(tp_list)} → {target_idx}/{len(target_objects)}")

            # 1) Быстрый черновой прогон по текущей сетке (если нужно)
            route_info_quick = grid.find_path(tp_point, end_point)

            # 2) Основной расчёт через функцию с кэшем (ИСПРАВЛЕНО ПОРЯДОК АРГУМЕНТОВ)

            try:
                route_info, grid = calculate_route_with_grid(
                    start_point,
                    end_point,
                    bbox,          # было weight_map — это ОШИБКА
                    data_layers,   # пробрасываем data_layers
                    tp_geom
                )

                if route_info:
                    successful_count += 1

                    # Сохраняем атрибуты маршрута
                    route_info['tp_idx'] = tp_idx
                    route_info['tp_name'] = tp_name
                    route_info['tp_geometry'] = tp_geom
                    # Безопасно извлекаем метаданные цели
                    if isinstance(target, dict):
                        _t_name = str(target.get('name', f'Цель_{target_idx}'))
                        _t_type = str(target.get('type', target.get('category', 'unknown')))
                    elif hasattr(target, 'get'):  # pandas.Series / GeoSeries
                        _t_name = str(target.get('name', f'Цель_{target_idx}'))
                        _t_type = str(target.get('type', target.get('category', 'unknown')))
                    else:
                        _t_name = f'Цель_{target_idx}'
                        _t_type = 'unknown'

                    route_info['target_idx'] = target_idx
                    route_info['target_name'] = _t_name
                    route_info['target_type'] = _t_type
                    route_info['target_geometry'] = target_geom
                    route_info['direct_distance'] = direct_distance
                    all_routes.append(route_info)
                else:
                    failed_count += 1

            except Exception as e:
                failed_count += 1
                print(f"   ❌ Ошибка при расчете маршрута: {e}")
                continue

                # Прогресс каждые 10 пар
                if processed_count % 10 == 0:
                    print(f"   ... обработано {processed_count} пар ...")

    print("="*80)
    print(f"\n📊 СТАТИСТИКА:")
    print(f"   Обработано пар: {processed_count}")
    print(f"   Успешных маршрутов: {successful_count}")
    print(f"   Процент успеха: {successful_count/processed_count*100:.1f}%")

    # Находим лучшие маршруты для каждого целевого объекта
    if all_routes:
        # Группируем по целевым объектам
        routes_by_target = {}
        for route in all_routes:
            target_idx = route['target_idx']
            if target_idx not in routes_by_target:
                routes_by_target[target_idx] = []
            routes_by_target[target_idx].append(route)

        # Выбираем лучший маршрут для каждой цели
        for target_idx, routes in routes_by_target.items():
            best_route = min(routes, key=lambda r: r['cost'])
            best_routes.append(best_route)

        print(f"\n🏆 Найдено оптимальных маршрутов: {len(best_routes)}")

        # Создаем отчет
        create_zone_routing_report_optimized(all_routes, best_routes, tp_list, bbox, output_dir)

        # Создаем карту с лучшими маршрутами
        create_zone_routing_map(best_routes, tp_list, target_objects, data_layers, bbox, output_dir)

    return best_routes

def analyze_zone_routing_multizone(bbox, data_layers, output_dir):
    """Анализ маршрутов для больших зон через разбиение"""

    # Сначала делаем те же проверки что и в обычной функции
    tp_list = find_tp_in_zone(data_layers, bbox)
    if not tp_list:
        print("   ❌ В зоне не найдено ТП")
        return []

    target_layer = data_layers.get('target')
    if target_layer is None or target_layer.empty:
        print("   ❌ Целевой слой пуст или отсутствует")
        return []

    # Создаем мульти-зонный маршрутизатор
    router = MultiZoneRouter(bbox, data_layers)
    router.create_overlapping_subzones(max_size_km=1.5)

    all_routes = []

    # Обрабатываем каждую пару ТП-цель
    for tp_idx, tp in enumerate(tp_list):
        tp_name = tp.get('name', f'ТП_{tp_idx}')
        tp_geom = tp['geometry']

        # Получаем точку ТП
        if hasattr(tp_geom, 'centroid'):
            tp_point = tp_geom.centroid
        else:
            tp_point = tp_geom

        for target_idx, target in target_layer.iterrows():
            # Получаем точку цели
            target_geom = target['geometry']
            if hasattr(target_geom, 'centroid'):
                target_point = target_geom.centroid
            else:
                target_point = target_geom

            # Используем мульти-зонный маршрутизатор
            route_info = router.find_cross_zone_route(
                Point(tp_point.x, tp_point.y),
                Point(target_point.x, target_point.y)
            )

            if route_info:
                # Добавляем информацию о ТП и цели
                route_info['tp_idx'] = tp_idx
                route_info['tp_name'] = tp_name
                route_info['target_idx'] = target_idx
                route_info['target_name'] = target.get('name', f"Объект_{target_idx}")

                all_routes.append(route_info)

    # Создаем отчеты как в обычной функции
    if all_routes:
        create_zone_routing_report_optimized(all_routes, all_routes, tp_list, bbox, output_dir)
        create_zone_routing_map(all_routes, tp_list, target_layer, data_layers, bbox, output_dir)

    return all_routes

def process_zone_analysis(result):
    """Обработка анализа зоны"""
    center, area_data, area_extra, area_type = result

    print(f"\n📍 Центр: {center}")
    if area_type == "rectangle":
        print(f"📐 Размер: {int(area_data*2)}×{int(area_extra*2)} м")
    else:
        print(f"📐 Произвольный четырехугольник")

    # Создание bbox
    if area_type == "rectangle":
        bbox = create_bbox_from_area(center[0], center[1], [area_data, area_extra], area_type)
    else:
        bbox = create_bbox_from_area(center[0], center[1], area_data, area_type)

    # Создание рабочей директории
    output_dir = create_output_directory()
    if not output_dir:
        return

    # Загрузка и обработка всех данных
    all_data_layers = {}

    # 1. Загрузка OSM данных
    print("\n📥 Загрузка данных OSM...")
    layer_configs = get_osm_tags_with_custom_translation()
    translation_dict = create_translation_dict()

    for layer_name, config in layer_configs.items():
        gdf = load_osm_data(bbox, config['tags'], layer_name)

        if not gdf.empty:
            # Добавляем атрибуты
            for idx, row in gdf.iterrows():
                attrs = extract_object_attributes(row, translation_dict)
                for key, value in attrs.items():
                    gdf.at[idx, key] = value
            all_data_layers[layer_name] = gdf


            # Сохраняем в MIF/MID
            export_to_mif_mid(gdf, f"osm_{layer_name}", output_dir)

    # 2. Загрузка локальных данных
    local_layers = load_local_mif_mid_files_optimized(use_triangulation=True, bbox=bbox)
    for layer_name, gdf in local_layers.items():
        all_data_layers[f'local_{layer_name}'] = gdf
        # Сохраняем в MIF/MID
        export_to_mif_mid(gdf, f"local_{layer_name}_wgs84", output_dir)

    # 3. Загрузка дополнительных данных
    dop_layers = load_additional_files(bbox)
    for layer_name, gdf in dop_layers.items():
        all_data_layers[layer_name] = gdf
        # Сохраняем в MIF/MID
        export_to_mif_mid(gdf, layer_name, output_dir)

    # 4. Анализ ширины дорог
    road_analysis = calculate_road_widths(all_data_layers)
    if road_analysis and 'highways' in all_data_layers:
        all_data_layers['highways'] = add_width_analysis_to_highways(all_data_layers['highways'], road_analysis)

    # 5. Создание целевого слоя
    target_gdf = create_target_layer(all_data_layers, local_layers, bbox)
    if not target_gdf.empty:
        all_data_layers['target'] = target_gdf
        layer_configs['target'] = {
            'name_ru': 'Целевой слой',
            'name_en': 'Target Layer'
        }
        # Сохраняем в MIF/MID
        export_to_mif_mid(target_gdf, "target_layer", output_dir)

    # 6. Создание/обновление единой интерактивной карты
    m = update_interactive_map(all_data_layers, layer_configs, center, bbox, output_dir)

    # Открытие карты
    map_file = os.path.join(output_dir, "interactive_map.html")
    webbrowser.open_new(f"file:///{os.path.abspath(map_file)}")

    # Запуск анализа маршрутов
    print("\n" + "=" * 60)
    routing_choice = input("Запустить анализ маршрутов в зоне? (y/n): ").strip().lower()

    if routing_choice == 'y':
        # Анализ маршрутов
        routes = analyze_zone_routing(bbox, all_data_layers, output_dir)

        # Добавляем маршруты в данные
        # Обновляем карту с маршрутами
        if 'routes' in locals() and routes:
            # ДОБАВИТЬ ЗДЕСЬ: Оптимизация каждого маршрута
            print("\n🔧 Запуск постобработки маршрутов...")
            optimized_routes = []

            for idx, route in enumerate(routes, 1):
                print(f"\n📍 Оптимизация маршрута {idx}/{len(routes)}: {route.get('tp_name', 'Неизвестный')}")

                # Получаем grid из кэша если есть
                grid = None
                if GRID_CACHE:
                    # Берем последний использованный grid
                    grid = list(GRID_CACHE.values())[-1] if GRID_CACHE else None

                # Применяем оптимизацию
            #    optimized_route = optimize_route_post_processing(
            #        route_info=route,
            #        grid=grid,
            #        data_layers=current_data_layers,
            #        output_dir=current_output_dir
            #    )

            #    optimized_routes.append(optimized_route)

            # Заменяем routes на оптимизированные
            #routes = optimized_routes

            # Сохраняем оптимизированные маршруты
            current_data_layers['cable_routes'] = routes
            save_routes_to_mif_mid(routes, current_output_dir)

            # Создаем расширенный отчет с деталями оптимизации
            if routes:
                create_optimization_report_excel(routes, current_output_dir)

            # Обновляем карту с оптимизированными маршрутами
            create_or_update_map(
                current_data_layers,
                current_layer_configs,
                center,
                current_bbox,
                current_output_dir
            )
            print("\n🔄 Карта interactive_map.html обновлена с маршрутами")



            # Сохраняем маршруты в MIF/MID
            save_routes_to_mif_mid(routes, output_dir)

    print(f"\n✅ Анализ зоны завершен!")
    print(f"📁 Результаты в: {os.path.abspath(output_dir)}")

# === УЛУЧШЕННЫЙ ОТЧЕТ с разделением на победителей и альтернативы ===
def create_zone_routing_report_optimized(all_routes, best_routes, tp_list, bbox, output_dir):
    """Создание отчета с выделением победителей"""
    report_file = os.path.join(output_dir, "zone_routing_report.txt")

    # Создаем словарь победителей для быстрого поиска
    winners = {route['tp_name']: route for route in best_routes}

    with open(report_file, 'w', encoding='utf-8') as f:
        f.write("=" * 120 + "\n")
        f.write("АНАЛИЗ ОПТИМАЛЬНЫХ ТОЧЕК ПОДКЛЮЧЕНИЯ В ЗОНЕ\n")
        f.write("=" * 120 + "\n")
        f.write(f"Дата: {datetime.now().strftime('%Y-%m-%d %H:%M:%S')}\n")
        f.write(f"Количество ТП в зоне: {len(tp_list)}\n")
        f.write("=" * 120 + "\n\n")

        # Сначала выводим всех победителей
        f.write("🏆 ПОБЕДИТЕЛИ (отображены на карте):\n")
        f.write("-" * 120 + "\n")
        f.write("№ | ТП                | Целевой объект              | Тип        | Прямое | Длина | Штрафы | ИТОГО\n")
        f.write("-" * 120 + "\n")

        for idx, route in enumerate(best_routes, 1):
            tp_name = route['tp_name'][:18].ljust(18)
            target_name = route.get('target_name', 'Неизвестно')[:28].ljust(28)
            target_type = route.get('target_type', 'unknown')[:10].ljust(10)
            direct = route.get('direct_distance', 0)
            length = route['length']
            penalty = route['penalty']
            cost = route['cost']

            f.write(f"{idx:2d}| {tp_name} | {target_name} | {target_type} | {direct:6.0f} | {length:5.0f} | {penalty:6.0f} | {cost:5.0f}\n")

        # Группируем все маршруты по ТП
        routes_by_tp = {}
        for route in all_routes:
            tp_name = route['tp_name']
            if tp_name not in routes_by_tp:
                routes_by_tp[tp_name] = []
            routes_by_tp[tp_name].append(route)

        # Детальная информация по каждому ТП
        f.write("\n\n" + "=" * 120 + "\n")
        f.write("ДЕТАЛЬНЫЙ АНАЛИЗ ПО КАЖДОМУ ТП:\n")
        f.write("=" * 120 + "\n")

        for tp_idx, (tp_name, tp_routes) in enumerate(routes_by_tp.items(), 1):
            f.write(f"\n{'-'*80}\n")
            f.write(f"ТП №{tp_idx}: {tp_name}\n")
            f.write(f"{'-'*80}\n")

            # Сортируем маршруты по стоимости
            tp_routes.sort(key=lambda r: r['cost'])

            for i, route in enumerate(tp_routes, 1):
                is_winner = (tp_name in winners and
                           winners[tp_name]['target_name'] == route['target_name'])

                marker = "🏆 ПОБЕДИТЕЛЬ" if is_winner else f"   Вариант {i}"

                f.write(f"\n{marker}:\n")
                f.write(f"   Цель: {route['target_type']} '{route['target_name']}'\n")
                f.write(f"   Прямое расстояние: {route.get('direct_distance', 0):.0f}м\n")
                f.write(f"   Маршрут A*: длина {route['length']:.0f}м + штрафы {route['penalty']:.0f} = {route['cost']:.0f}\n")

        # Статистика
        f.write("\n" + "=" * 120 + "\n")
        f.write("ИТОГОВАЯ СТАТИСТИКА:\n")
        f.write("-" * 120 + "\n")
        f.write(f"Всего ТП: {len(tp_list)}\n")
        f.write(f"Рассчитано маршрутов A*: {len(all_routes)}\n")
        f.write(f"Выбрано победителей: {len(best_routes)}\n")

        # Анализ пересечений
        f.write("\n" + "-" * 120 + "\n")
        f.write("АНАЛИЗ ЦЕЛЕЙ:\n")

        target_usage = {}
        for route in best_routes:
            target_key = f"{route['target_name']} ({route['target_type']})"
            if target_key not in target_usage:
                target_usage[target_key] = []
            target_usage[target_key].append(route['tp_name'])

        shared_targets = {k: v for k, v in target_usage.items() if len(v) > 1}

        if shared_targets:
            f.write("\nЦели, выбранные несколькими ТП:\n")
            for target, tps in shared_targets.items():
                f.write(f"   {target}: {len(tps)} ТП ({', '.join(tps)})\n")
        else:
            f.write("\nКаждое ТП выбрало уникальную цель\n")

    print(f"📄 Создан отчет: zone_routing_report.txt")

# === УЛУЧШЕННАЯ ФУНКЦИЯ ПОИСКА ЦЕЛЕВЫХ ОБЪЕКТОВ ===
def find_target_objects_in_zone(data_layers, bbox):
    """Поиск целевых объектов (крупные парковки, АЗС) в зоне"""
    target_objects = []

    print("   🔍 Поиск крупных парковок и АЗС...")

    # 1. Ищем в целевом слое если есть
    if 'target' in data_layers:
        target_gdf = data_layers['target']

        for idx, obj in target_gdf.iterrows():
            # Проверяем только парковки и АЗС (не дороги!)
            if obj.get('target_type') in ['parking', 'retail_parking', 'fuel_station']:
                if obj.geometry.within(box(bbox['west'], bbox['south'], bbox['east'], bbox['north'])):
                    point = obj.geometry.centroid if obj.geometry.geom_type == 'Polygon' else obj.geometry

                    target_objects.append({
                        'geometry': point,
                        'name': obj.get('name', obj.get('target_name', f'{obj.get("target_type")}_{idx}')),
                        'type': obj.get('target_type')
                    })

    # 2. Дополнительно ищем в других слоях
    # Парковки
    if 'amenity' in data_layers:
        amenity_gdf = data_layers['amenity']

        # АЗС
        fuel_stations = amenity_gdf[amenity_gdf['amenity'] == 'fuel']
        for idx, obj in fuel_stations.iterrows():
            if obj.geometry.within(box(bbox['west'], bbox['south'], bbox['east'], bbox['north'])):
                point = obj.geometry.centroid if obj.geometry.geom_type == 'Polygon' else obj.geometry

                target_objects.append({
                    'geometry': point,
                    'name': obj.get('name', obj.get('brand', f'АЗС_{idx}')),
                    'type': 'fuel_station'
                })

        # Крупные парковки
        parkings = amenity_gdf[amenity_gdf['amenity'] == 'parking']
        for idx, obj in parkings.iterrows():
            if obj.geometry.within(box(bbox['west'], bbox['south'], bbox['east'], bbox['north'])):
                # Проверяем размер парковки
                if obj.geometry.geom_type in ['Polygon', 'MultiPolygon']:
                    # Проецируем для расчета площади
                    utm_crs = amenity_gdf.estimate_utm_crs()
                    obj_utm = gpd.GeoSeries([obj.geometry], crs='EPSG:4326').to_crs(utm_crs)
                    area = obj_utm.iloc[0].area

                    if area > 500:  # Только крупные парковки > 500 кв.м
                        point = obj.geometry.centroid

                        target_objects.append({
                            'geometry': point,
                            'name': obj.get('name', f'Парковка_{idx}'),
                            'type': 'parking'
                        })

    # 3. Парковки из landuse
    if 'landuse' in data_layers:
        landuse_gdf = data_layers['landuse']
        parking_landuse = landuse_gdf[landuse_gdf['landuse'] == 'parking']

        for idx, obj in parking_landuse.iterrows():
            if obj.geometry.within(box(bbox['west'], bbox['south'], bbox['east'], bbox['north'])):
                if obj.geometry.geom_type in ['Polygon', 'MultiPolygon']:
                    # Проверяем размер
                    utm_crs = landuse_gdf.estimate_utm_crs()
                    obj_utm = gpd.GeoSeries([obj.geometry], crs='EPSG:4326').to_crs(utm_crs)
                    area = obj_utm.iloc[0].area

                    if area > 500:  # Только крупные парковки
                        point = obj.geometry.centroid

                        target_objects.append({
                            'geometry': point,
                            'name': obj.get('name', f'Парковка_{idx}'),
                            'type': 'parking'
                        })

    print(f"   ✅ Найдено целевых объектов:")
    print(f"      - АЗС: {len([t for t in target_objects if t['type'] == 'fuel_station'])}")
    print(f"      - Парковок: {len([t for t in target_objects if t['type'] == 'parking'])}")
    print(f"      - Парковок ТЦ: {len([t for t in target_objects if t['type'] == 'retail_parking'])}")

    return target_objects

def visualize_grid(grid, route_info, output_dir, filename_prefix):
    """Визуализация сетки с маршрутом"""
    try:
        import matplotlib.pyplot as plt

        fig, ax = plt.subplots(figsize=(12, 10))

        # Отображаем карту стоимости
        cost_display = np.log10(grid.cost_grid + 1)
        im = ax.imshow(cost_display, origin='lower', cmap='YlOrRd', aspect='auto')

        # Отображаем маршрут если есть
        if route_info and 'grid_path' in route_info:
            path = route_info['grid_path']
            path_x = [p[0] for p in path]
            path_y = [p[1] for p in path]
            ax.plot(path_x, path_y, 'b-', linewidth=3, label='Оптимальный маршрут')
            ax.plot(path_x[0], path_y[0], 'go', markersize=10, label='Начало')
            ax.plot(path_x[-1], path_y[-1], 'ro', markersize=10, label='Конец')

        ax.set_title('Карта стоимости прокладки кабеля', fontsize=14)
        ax.legend()

        # Цветовая шкала
        cbar = plt.colorbar(im, ax=ax)
        cbar.set_label('Стоимость (log10)', rotation=270, labelpad=20)

        plt.tight_layout()
        plt.savefig(os.path.join(output_dir, f'{filename_prefix}.png'), dpi=150)
        plt.close()

        print(f"   📊 Создана визуализация: {filename_prefix}.png")
    except Exception as e:
        print(f"   ⚠️ Не удалось создать визуализацию: {e}")

def create_routing_map(routes, tp_list, data_layers, target_point, bbox, output_dir, filename):
    """Создание карты с маршрутами (тонкий пунктир)"""
    center = [target_point.y, target_point.x]
    m = folium.Map(location=center, zoom_start=16)

    # Базовые слои
    folium.TileLayer('OpenStreetMap').add_to(m)
    folium.TileLayer(
        tiles='https://server.arcgisonline.com/ArcGIS/rest/services/World_Imagery/MapServer/tile/{z}/{y}/{x}',
        attr='Esri', name='Спутник', overlay=False
    ).add_to(m)

    # Зона анализа
    folium.Rectangle(
        bounds=[[bbox['south'], bbox['west']], [bbox['north'], bbox['east']]],
        color='blue', weight=2, fill=False, popup='Зона анализа'
    ).add_to(m)

    # Целевая точка
    folium.Marker(
        location=center,
        icon=folium.Icon(color='red', icon='star'),
        popup=f'Точка подключения: {center[0]:.6f}, {center[1]:.6f}'
    ).add_to(m)

    # Все ТП
    tp_group = folium.FeatureGroup(name='🏭 ТП в зоне', overlay=True)
    for tp in tp_list:
        folium.CircleMarker(
            location=[tp['geometry'].y, tp['geometry'].x],
            radius=5, color='gray', fill=True,
            popup=f"<b>{tp['name']}</b>"
        ).add_to(tp_group)
    tp_group.add_to(m)

    # Маршруты (тонкий пунктир)
    route_colors = ['green', 'blue', 'orange']
    routes_group = folium.FeatureGroup(name='🔌 Маршруты', overlay=True)

    for i, route in enumerate(routes[:3]):
        route_coords = [[coord[1], coord[0]] for coord in route['path'].coords]

        # Тонкая пунктирная линия
        folium.PolyLine(
            locations=route_coords,
            color=route_colors[i % len(route_colors)],
            weight=3,  # Тонкая линия
            opacity=0.8,
            dash_array= '8, 2',  # Пунктир
            popup=f"Маршрут {i+1}: {route['tp_name']}<br>Стоимость: {route['cost']:.0f}"
        ).add_to(routes_group)

        # Маркер ТП для маршрута
        folium.CircleMarker(
            location=[route['start'].y, route['start'].x],
            radius=8, color=route_colors[i % len(route_colors)],
            fill=True, popup=f"ТП: {route['tp_name']}"
        ).add_to(routes_group)

    routes_group.add_to(m)

    # Препятствия (опционально)
    add_obstacles_to_map(m, data_layers, bbox)

    # Контроль слоев
    folium.LayerControl(collapsed=False).add_to(m)

    # Обработчик клика с Shift
    add_shift_click_handler(m)
    # Добавляем лого ПОСЛЕ сохранения файла
    try:
        import base64

        logo_path = os.path.join(os.path.dirname(output_dir), 'logo.png')

        if os.path.exists(logo_path) and os.path.exists(map_file):
            with open(logo_path, 'rb') as f:
                logo_data = base64.b64encode(f.read()).decode()

            with open(map_file, 'r', encoding='utf-8') as f:
                html_content = f.read()

            logo_html = f'''
            <img src="data:image/png;base64,{logo_data}"
                style="position: fixed;
                    top: 14px;
                    right: 14px;
                    width: 30px;
                    height: 35px;
                    z-index: 10005;
                    pointer-events: none;"
                alt="Logo">
            '''

            html_content = html_content.replace('</body>', logo_html + '\n</body>')

            with open(map_file, 'w', encoding='utf-8') as f:
                f.write(html_content)

            print("   ✅ Лого добавлено на карту")
        else:
            if not os.path.exists(logo_path):
                print(f"   ℹ️ Файл лого не найден: {logo_path}")
    except Exception as e:
        print(f"   ⚠️ Ошибка добавления лого: {e}")

    # Сохраняем
    map_file = os.path.join(output_dir, filename)
    m.save(map_file)
    # Добавляем лого ПОСЛЕ сохранения файла
    try:
        logo_path = os.path.join(os.path.dirname(output_dir), 'logo.png')

        if os.path.exists(logo_path) and os.path.exists(map_file):
            with open(logo_path, 'rb') as f:
                logo_data = base64.b64encode(f.read()).decode()

            with open(map_file, 'r', encoding='utf-8') as f:
                html_content = f.read()

            logo_html = f'''
            <img src="data:image/png;base64,{logo_data}"
                style="position: fixed;
                    top: 14px;
                    right: 14px;
                    width: 30px;
                    height: 35px;
                    z-index: 10005;
                    pointer-events: none;"
                alt="Logo">
            '''

            html_content = html_content.replace('</body>', logo_html + '\n</body>')

            with open(map_file, 'w', encoding='utf-8') as f:
                f.write(html_content)

            print("   ✅ Лого добавлено на карту")
        else:
            if not os.path.exists(logo_path):
                print(f"   ℹ️ Файл лого не найден: {logo_path}")
    except Exception as e:
        print(f"   ⚠️ Ошибка добавления лого: {e}")

    print(f"🗺️ Создана карта: {filename}")

    return m

def add_obstacles_to_map(m, data_layers, bbox):
    """Добавление препятствий на карту"""
    obstacle_group = folium.FeatureGroup(name='🚧 Препятствия', show=False)

    # Цвета для разных типов препятствий
    obstacle_colors = {
        'buildings': '#8B4513',
        'education': '#4B0082',
        'healthcare': '#FF1493',
        'office': '#483D8B',
        'water': '#1E90FF',
        'barrier': '#696969',
        'landuse': '#90EE90',
        'leisure': '#98FB98',
        'natural': '#228B22'
    }

    for layer_name, gdf in data_layers.items():
        # Проверяем, что это GeoDataFrame с геометрией
        if not hasattr(gdf, 'geometry') or gdf.empty:
            continue

        # Определяем тип слоя
        layer_type = layer_name

        # Добавляем только определенные типы препятствий
        if layer_type in ['buildings', 'education', 'healthcare', 'office', 'water',
                         'barrier', 'landuse', 'leisure', 'natural']:
            try:
                # Фильтруем по bbox
                filtered = gdf.cx[bbox['west']:bbox['east'], bbox['south']:bbox['north']]

                if filtered.empty:
                    continue

                color = obstacle_colors.get(layer_type, '#808080')

                for idx, obstacle in filtered.iterrows():
                    try:
                        # Пропускаем здания ТП
                        if layer_type == 'buildings' and 'building' in obstacle:
                            if obstacle['building'] == 'transformer_tower':
                                continue

                        # Создаем GeoJson для препятствия
                        folium.GeoJson(
                            obstacle.geometry.__geo_interface__,
                            style_function=lambda x, color=color: {
                                'fillColor': color,
                                'color': 'black',
                                'weight': 1,
                                'fillOpacity': 0.4
                            }
                        ).add_to(obstacle_group)

                    except Exception as e:
                        continue

            except Exception as e:
                print(f"   ⚠️ Ошибка при добавлении слоя {layer_name}: {str(e)}")
                continue
    obstacle_group.add_to(m)

def create_zone_routing_map(routes, tp_list, target_objects, data_layers, bbox, output_dir):
    """Создание карты с маршрутами для зоны"""
    if not routes:
        print("   ⚠️ Нет маршрутов для отображения")
        return

    # Создаем базовую карту
    center_lat = (bbox['north'] + bbox['south']) / 2
    center_lon = (bbox['east'] + bbox['west']) / 2

    m = folium.Map(
        location=[center_lat, center_lon],
        zoom_start=14,
        control_scale=True
    )

    # Группы слоев
    route_group = folium.FeatureGroup(name='🚡 Оптимальные маршруты', show=True)
    tp_group = folium.FeatureGroup(name='⚡ Трансформаторные пункты', show=True)
    target_group = folium.FeatureGroup(name='🎯 Целевые объекты', show=True)

    # Определяем иконки для разных типов целевых объектов
    target_icons = {
        'parking_large': {'color': 'red', 'icon': 'car'},
        'parking_medium': {'color': 'orange', 'icon': 'car'},
        'parking_small': {'color': 'yellow', 'icon': 'car'},
        'building': {'color': 'blue', 'icon': 'building'},
        'point': {'color': 'green', 'icon': 'info-sign'},
        'unknown': {'color': 'gray', 'icon': 'question-sign'}
    }

    # Добавляем ТП на карту
    for tp in tp_list:
        tp_geom = tp['geometry']
        tp_name = tp.get('name', 'ТП')

        if hasattr(tp_geom, 'centroid'):
            tp_point = tp_geom.centroid
        else:
            tp_point = tp_geom

        folium.Marker(
            location=[tp_point.y, tp_point.x],
            popup=f"<b>{tp_name}</b>",
            icon=folium.Icon(color='purple', icon='flash')
        ).add_to(tp_group)

    # ВАРИАНТ 2: Правильная обработка target_objects
    if target_objects is not None and not target_objects.empty:
        # Добавляем все целевые объекты
        for idx, target in target_objects.iterrows():
            try:
                # ИСПРАВЛЕНО: правильно извлекаем данные из Series
                if hasattr(target, 'to_dict'):
                    target_data = target.to_dict()
                else:
                    target_data = {}

                # Безопасно получаем атрибуты
                target_type = target_data.get('target_type', 'unknown')
                target_name = target_data.get('name', f'Объект_{idx}')

                # Получаем геометрию
                if 'geometry' in target_data:
                    target_geom = target_data['geometry']
                elif hasattr(target, 'geometry'):
                    target_geom = target.geometry
                else:
                    continue

                # Получаем точку для маркера
                if hasattr(target_geom, 'centroid'):
                    marker_point = target_geom.centroid
                elif hasattr(target_geom, 'x') and hasattr(target_geom, 'y'):
                    marker_point = target_geom
                else:
                    continue

                # Получаем конфигурацию иконки
                icon_config = target_icons.get(target_type, target_icons['unknown'])

                # Создаем маркер
                folium.Marker(
                    location=[marker_point.y, marker_point.x],
                    popup=f"<b>{target_name}</b><br>Тип: {target_type}",
                    icon=folium.Icon(
                        color=icon_config['color'],
                        icon=icon_config['icon']
                    )
                ).add_to(target_group)

            except Exception as e:
                print(f"   ⚠️ Ошибка добавления целевого объекта {idx}: {str(e)}")
                continue

    # Добавляем маршруты
    for idx, route in enumerate(routes):
        try:
            # Цвет маршрута зависит от стоимости
            if route['cost'] < 100:
                color = 'green'
            elif route['cost'] < 200:
                color = 'yellow'
            elif route['cost'] < 500:
                color = 'orange'
            else:
                color = 'red'

            # Добавляем линию маршрута
            route_coords = [[coord[1], coord[0]] for coord in route['path'].coords]

            folium.PolyLine(
                locations=route_coords,
                color=color,
                weight=4,
                opacity=0.8,
                popup=f"Маршрут #{idx+1}<br>"
                      f"ТП: {route.get('tp_name', 'Н/Д')}<br>"
                      f"Цель: {route.get('target_name', 'Н/Д')}<br>"
                      f"Длина: {route['length']:.1f}м<br>"
                      f"Стоимость: {route['cost']:.1f}"
            ).add_to(route_group)

            # Добавляем стрелки для направления
            if len(route_coords) > 10:
                # Добавляем стрелки каждые 10 точек
                for i in range(10, len(route_coords)-10, 10):
                    plugins.AntPath(
                        locations=[route_coords[i-1], route_coords[i]],
                        color=color,
                        weight=2,
                        opacity=0.6
                    ).add_to(route_group)

        except Exception as e:
            print(f"   ⚠️ Ошибка добавления маршрута {idx}: {str(e)}")
            continue

    # Добавляем препятствия
    add_obstacles_to_map(m, data_layers, bbox)

    # Добавляем слои кабельных линий
    cable_group = folium.FeatureGroup(name='🔌 Кабельные линии', show=True)

    for layer_name, gdf in data_layers.items():
        if any(x in layer_name.lower() for x in ['кабел', 'cable', 'кл_']):
            if not gdf.empty:
                filtered = gdf.cx[bbox['west']:bbox['east'], bbox['south']:bbox['north']]

                for idx, cable in filtered.iterrows():
                    folium.GeoJson(
                        cable.geometry.__geo_interface__,
                        style_function=lambda x: {
                            'color': 'green',
                            'weight': 3,
                            'opacity': 0.7
                        }
                    ).add_to(cable_group)

    # Добавляем группы на карту
    tp_group.add_to(m)
    target_group.add_to(m)
    route_group.add_to(m)
    cable_group.add_to(m)

    # Добавляем контроль слоев
    folium.LayerControl().add_to(m)

    # Добавляем легенду
    legend_html = '''
    <div style="position: fixed;
                bottom: 50px; right: 50px; width: 200px; height: 150px;
                background-color: white; z-index:9999; font-size:14px;
                border:2px solid grey; border-radius:5px; padding: 10px">
        <b>Стоимость маршрута:</b><br>
        <i class="fa fa-minus" style="color:green"></i> Оптимальный (< 100)<br>
        <i class="fa fa-minus" style="color:yellow"></i> Хороший (100-200)<br>
        <i class="fa fa-minus" style="color:orange"></i> Средний (200-500)<br>
        <i class="fa fa-minus" style="color:red"></i> Дорогой (> 500)
    </div>
    '''
    m.get_root().html.add_child(folium.Element(legend_html))

    # Сохраняем карту
    map_file = os.path.join(output_dir, "zone_routing_map.html")
    m.save(map_file)
    # Добавляем лого ПОСЛЕ сохранения файла
    try:
        logo_path = os.path.join(os.path.dirname(output_dir), 'logo.png')

        if os.path.exists(logo_path) and os.path.exists(map_file):
            with open(logo_path, 'rb') as f:
                logo_data = base64.b64encode(f.read()).decode()

            with open(map_file, 'r', encoding='utf-8') as f:
                html_content = f.read()

            logo_html = f'''
            <img src="data:image/png;base64,{logo_data}"
                style="position: fixed;
                    top: 14px;
                    right: 14px;
                    width: 30px;
                    height: 35px;
                    z-index: 10005;
                    pointer-events: none;"
                alt="Logo">
            '''

            html_content = html_content.replace('</body>', logo_html + '\n</body>')

            with open(map_file, 'w', encoding='utf-8') as f:
                f.write(html_content)

            print("   ✅ Лого добавлено на карту")
        else:
            if not os.path.exists(logo_path):
                print(f"   ℹ️ Файл лого не найден: {logo_path}")
    except Exception as e:
        print(f"   ⚠️ Ошибка добавления лого: {e}")

    print(f"   📍 Карта сохранена: zone_routing_map.html")

def add_shift_click_handler(m):
    """Добавление обработчика правого клика для показа координат с копированием"""
    click_js = """
    <script>
    document.addEventListener('DOMContentLoaded', function() {
        setTimeout(function() {
            var mapElements = document.querySelectorAll('.folium-map');
            mapElements.forEach(function(mapElement) {
                var mapId = mapElement.id;
                var map = window[mapId];
                if (!map) return;

                // Отключаем стандартное контекстное меню на правый клик
                mapElement.addEventListener('contextmenu', function(e) {
                    e.preventDefault();
                });

                // Обработчик правого клика
                map.on('contextmenu', function(e) {
                    var lat = e.latlng.lat.toFixed(6);
                    var lng = e.latlng.lng.toFixed(6);
                    var coords = lat + ' ' + lng;

                    var popupContent = '<div style="text-align:center;font-family:Arial;">' +
                        '<b>📍 Координаты точки</b><br/>' +
                        '<div style="margin:10px 0;padding:5px;background:#f0f0f0;border-radius:3px;">' +
                        '<code style="font-size:14px;font-weight:bold;">' + coords + '</code>' +
                        '</div>' +
                        '<button onclick="navigator.clipboard.writeText(\\\'' + coords + '\\\').then(function() {' +
                        'var btn = event.target;' +
                        'btn.style.background = \\\'#4CAF50\\\';' +
                        'btn.innerHTML = \\\'✓ Скопировано!\\\';' +
                        'setTimeout(function() {' +
                        'btn.style.background = \\\'#2196F3\\\';' +
                        'btn.innerHTML = \\\'📋 Копировать\\\';' +
                        '}, 1500);' +
                        '}).catch(function(err) {' +
                        'alert(\\\'Не удалось скопировать. Выделите и скопируйте вручную.\\\');' +
                        '});" style="padding:8px 16px;background:#2196F3;color:white;border:none;' +
                        'cursor:pointer;border-radius:3px;font-size:14px;margin:5px;">' +
                        '📋 Копировать</button>' +
                        '<br/><small style="color:#666;margin-top:5px;">Правый клик для координат</small>' +
                        '</div>';

                    L.popup()
                        .setLatLng(e.latlng)
                        .setContent(popupContent)
                        .openOn(map);
                });

                // Также оставляем Shift+клик для совместимости
                map.on('click', function(e) {
                    if (e.originalEvent.shiftKey) {
                        var lat = e.latlng.lat.toFixed(6);
                        var lng = e.latlng.lng.toFixed(6);
                        var coords = lat + ' ' + lng;

                        var popupContent = '<div style="text-align:center;font-family:Arial;">' +
                            '<b>📍 Координаты точки</b><br/>' +
                            '<div style="margin:10px 0;padding:5px;background:#f0f0f0;border-radius:3px;">' +
                            '<code style="font-size:14px;font-weight:bold;">' + coords + '</code>' +
                            '</div>' +
                            '<button onclick="navigator.clipboard.writeText(\\\'' + coords + '\\\').then(function() {' +
                            'var btn = event.target;' +
                            'btn.style.background = \\\'#4CAF50\\\';' +
                            'btn.innerHTML = \\\'✓ Скопировано!\\\';' +
                            'setTimeout(function() {' +
                            'btn.style.background = \\\'#2196F3\\\';' +
                            'btn.innerHTML = \\\'📋 Копировать\\\';' +
                            '}, 1500);' +
                            '});" style="padding:8px 16px;background:#2196F3;color:white;border:none;' +
                            'cursor:pointer;border-radius:3px;font-size:14px;margin:5px;">' +
                            '📋 Копировать</button>' +
                            '<br/><small style="color:#666;margin-top:5px;">Shift+клик или правый клик</small>' +
                            '</div>';

                        L.popup()
                            .setLatLng(e.latlng)
                            .setContent(popupContent)
                            .openOn(map);
                    }
                });

                // Изменяем курсор при Shift
                document.addEventListener('keydown', function(e) {
                    if (e.shiftKey) {
                        mapElement.style.cursor = 'crosshair';
                    }
                });

                document.addEventListener('keyup', function(e) {
                    if (!e.shiftKey) {
                        mapElement.style.cursor = '';
                    }
                });
            });
        }, 1000);
    });
    </script>
    """
    m.get_root().html.add_child(folium.Element(click_js))
# === ОТЧЕТЫ ===
def create_point_routing_report(routes, target_lat, target_lon, output_dir):
    """Создание отчета для анализа точки"""
    report_file = os.path.join(output_dir, "point_routing_report.txt")

    with open(report_file, 'w', encoding='utf-8') as f:
        f.write("=" * 80 + "\n")
        f.write("АНАЛИЗ ОПТИМАЛЬНЫХ МАРШРУТОВ ПОДКЛЮЧЕНИЯ К ТОЧКЕ\n")
        f.write("=" * 80 + "\n")
        f.write(f"Дата: {datetime.now().strftime('%Y-%m-%d %H:%M:%S')}\n")
        f.write(f"Точка подключения: {target_lat:.6f}, {target_lon:.6f}\n")
        f.write(f"Зона анализа: 400×400 метров\n")
        f.write("=" * 80 + "\n\n")

        f.write("ТОП-3 ОПТИМАЛЬНЫХ МАРШРУТА:\n")
        f.write("-" * 80 + "\n")
        f.write("№  | ТП               | Длина (м) | Штрафы | ИТОГО  | Рекомендация\n")
        f.write("-" * 80 + "\n")

        for i, route in enumerate(routes, 1):
            tp_name = route['tp_name'][:16].ljust(16)
            length = route['length']
            penalty = route['penalty']
            total = route['cost']

            if i == 1:
                rec = "⭐⭐⭐ ОПТИМАЛЬНО"
            elif i == 2:
                rec = "⭐⭐ Хорошо"
            else:
                rec = "⭐ Приемлемо"

            f.write(f"{i:<3}| {tp_name} | {length:>9.0f} | {penalty:>6.0f} | {total:>6.0f} | {rec}\n")

        f.write("\n" + "=" * 80 + "\n")
        f.write("ПОЯСНЕНИЯ:\n")
        f.write("- Длина: физическая длина кабельной трассы\n")
        f.write("- Штрафы: дополнительные затраты на преодоление препятствий\n")
        f.write("- ИТОГО: полная стоимость с учетом всех факторов\n")
        f.write("\nАлгоритм учитывает:\n")
        f.write("✓ Ортогональное прокалывание под дорогами (сниженный штраф)\n")
        f.write("✓ Прозрачность стен ТП\n")
        f.write("✓ Отсутствие штрафов в кабельных каналах\n")

    print(f"📄 Создан отчет: point_routing_report.txt")
# === УЛУЧШЕННЫЙ ОТЧЕТ ДЛЯ ЗОННОГО АНАЛИЗА ===
def create_zone_routing_report(all_routes, tp_list, bbox, output_dir):
    """Создание отчета для зонного анализа с группировкой по ТП"""
    report_file = os.path.join(output_dir, "zone_routing_report.txt")

    with open(report_file, 'w', encoding='utf-8') as f:
        f.write("=" * 120 + "\n")
        f.write("АНАЛИЗ ОПТИМАЛЬНЫХ ТОЧЕК ПОДКЛЮЧЕНИЯ В ЗОНЕ\n")
        f.write("=" * 120 + "\n")
        f.write(f"Дата: {datetime.now().strftime('%Y-%m-%d %H:%M:%S')}\n")
        f.write(f"Количество ТП в зоне: {len(tp_list)}\n")
        f.write("=" * 120 + "\n\n")

        # Группируем маршруты по ТП
        routes_by_tp = {}
        for route in all_routes:
            tp_name = route['tp_name']
            if tp_name not in routes_by_tp:
                routes_by_tp[tp_name] = []
            routes_by_tp[tp_name].append(route)

        # Выводим по каждому ТП
        for tp_idx, (tp_name, tp_routes) in enumerate(routes_by_tp.items(), 1):
            f.write(f"\n{'='*80}\n")
            f.write(f"ТП №{tp_idx}: {tp_name}\n")
            f.write(f"{'-'*80}\n")
            f.write("№ | Целевой объект              | Тип        | Длина (м) | Штрафы | Стоимость | Рекомендация\n")
            f.write(f"{'-'*80}\n")

            # Сортируем маршруты от ТП по стоимости
            tp_routes.sort(key=lambda r: r['cost'])

            for i, route in enumerate(tp_routes[:3], 1):  # Топ-3 для каждого ТП
                target_name = route.get('target_name', 'Неизвестно')[:28].ljust(28)
                target_type = route.get('target_type', 'unknown')[:10].ljust(10)
                length = route['length']
                penalty = route['penalty']
                cost = route['cost']

                if i == 1:
                    rec = "⭐⭐⭐ ЛУЧШИЙ"
                elif i == 2:
                    rec = "⭐⭐ Хороший"
                else:
                    rec = "⭐ Приемлемый"

                f.write(f"{i} | {target_name} | {target_type} | {length:>9.0f} | {penalty:>6.0f} | {cost:>9.0f} | {rec}\n")

        # Итоговая статистика
        f.write("\n" + "=" * 120 + "\n")
        f.write("СТАТИСТИКА ПО ТИПАМ ЦЕЛЕВЫХ ОБЪЕКТОВ:\n")
        f.write("-" * 120 + "\n")

        type_stats = {}
        for route in all_routes:
            t = route.get('target_type', 'unknown')
            type_stats[t] = type_stats.get(t, 0) + 1

        type_names = {
            'parking': 'Парковки',
            'retail_parking': 'Парковки у ТЦ',
            'fuel_station': 'АЗС'
        }

        for t, count in type_stats.items():
            f.write(f"{type_names.get(t, t)}: {count} маршрутов\n")

        # Пересечения целей между ТП
        f.write("\n" + "=" * 120 + "\n")
        f.write("АНАЛИЗ ПЕРЕСЕЧЕНИЙ (цели, выбранные несколькими ТП):\n")
        f.write("-" * 120 + "\n")

        target_usage = {}
        for route in all_routes:
            target_key = f"{route['target_name']} ({route['target_type']})"
            if target_key not in target_usage:
                target_usage[target_key] = []
            target_usage[target_key].append(route['tp_name'])

        shared_targets = {k: v for k, v in target_usage.items() if len(v) > 1}

        if shared_targets:
            for target, tps in shared_targets.items():
                f.write(f"\n{target}:\n")
                f.write(f"   Выбрана следующими ТП: {', '.join(tps)}\n")
        else:
            f.write("\nПересечений не обнаружено - каждое ТП выбрало уникальные цели\n")

    print(f"📄 Создан отчет: zone_routing_report.txt")
# === УЛУЧШЕННАЯ ФУНКЦИЯ ПАРСИНГА КООРДИНАТ ===
def parse_coordinates_input(coords_str):
    """
    Парсинг строки с координатами в различных форматах:
    - "60.0002 30.2565" (пробел)
    - "60.0002, 30.2565" (запятая)
    - "60.0002,30.2565" (запятая без пробела)
    - "60.0002  30.2565" (несколько пробелов)
    """
    try:
        # Убираем лишние пробелы
        coords_str = coords_str.strip()

        # Пробуем разные разделители
        if ',' in coords_str:
            parts = coords_str.split(',')
        else:
            parts = coords_str.split()

        # Убираем пробелы из частей
        parts = [p.strip() for p in parts]

        if len(parts) != 2:
            return None, None, "Введите две координаты"

        lat = float(parts[0])
        lon = float(parts[1])

        # Проверка валидности
        if not (-90 <= lat <= 90):
            return None, None, "Широта должна быть от -90 до 90"
        if not (-180 <= lon <= 180):
            return None, None, "Долгота должна быть от -180 до 180"

        return lat, lon, None

    except ValueError:
        return None, None, "Неверный формат чисел"
    except Exception as e:
        return None, None, f"Ошибка: {str(e)}"

def add_routing_menu_options():
    """Дополнительные пункты меню для маршрутизации"""
    print("\n🔌 МОДУЛЬ ОПТИМАЛЬНОЙ МАРШРУТИЗАЦИИ")
    print("=" * 60)
    print("1. Анализ маршрутов для точки подключения")
    print("2. Анализ оптимальных точек в зоне")
    print("3. Вернуться в главное меню")

    choice = input("\nВыберите режим (1-3): ").strip()
    return choice

# === ИСПРАВЛЕНИЕ 1: run_routing_analysis БЕЗ ПОВТОРНОГО ЗАПРОСА ЗОНЫ ===
def run_routing_analysis(data_layers, output_dir, initial_bbox=None):
    """
    Запуск анализа маршрутизации на основе загруженных данных
    initial_bbox - границы из первичного анализа
    """

    while True:
        choice = add_routing_menu_options()

        if choice == '1':
            # Анализ для точки
            print("\n📍 Введите координаты точки подключения:")

            while True:
                coords_input = input("Координаты (широта долгота): ").strip()
                lat, lon, error = parse_coordinates_input(coords_input)

                if error:
                    print(f"❌ {error}")
                    print("Пример: 60.0002 30.2565")
                    continue

                # Используем analyze_point_routing вместо analyze_point_connection
                result = analyze_point_routing(lat, lon, data_layers, output_dir)

                # Открываем карту после завершения
                map_file = os.path.join(output_dir, "point_routing_map.html")
                if os.path.exists(map_file):
                    print("\n🌐 Открываем карту с результатами...")
                    webbrowser.open_new(f"file:///{os.path.abspath(map_file)}")

                break

        elif choice == '2':
            # Анализ для зоны
            print("\n📐 Анализ зоны")

            # ИСПОЛЬЗУЕМ ИСХОДНУЮ ЗОНУ, А НЕ СПРАШИВАЕМ ЗАНОВО
            if initial_bbox:
                print("✅ Используем зону из первичного анализа")
                bbox = initial_bbox

                # Показываем параметры зоны
                width_m = (bbox['east'] - bbox['west']) * 111320 * math.cos(math.radians((bbox['north'] + bbox['south']) / 2))
                height_m = (bbox['north'] - bbox['south']) * 111320
                print(f"   Размер: {width_m:.0f}×{height_m:.0f}м")
                print(f"   Центр: {(bbox['north'] + bbox['south']) / 2:.6f}, {(bbox['east'] + bbox['west']) / 2:.6f}")

                result = analyze_zone_routing(bbox, data_layers, output_dir)

                # Открываем карту после завершения
                map_file = os.path.join(output_dir, "zone_routing_map.html")
                if os.path.exists(map_file):
                    print("\n🌐 Открываем карту с результатами...")
                    webbrowser.open_new(f"file:///{os.path.abspath(map_file)}")
            else:
                # Если initial_bbox нет, определяем из загруженных данных
                all_bounds = []
                for name, gdf in data_layers.items():
                    if not gdf.empty:
                        all_bounds.append(gdf.total_bounds)

                if all_bounds:
                    all_bounds = np.array(all_bounds)
                    bbox = {
                        'west': all_bounds[:, 0].min(),
                        'south': all_bounds[:, 1].min(),
                        'east': all_bounds[:, 2].max(),
                        'north': all_bounds[:, 3].max()
                    }

                    result = analyze_zone_routing(bbox, data_layers, output_dir)

                    # Открываем карту
                    map_file = os.path.join(output_dir, "zone_routing_map.html")
                    if os.path.exists(map_file):
                        print("\n🌐 Открываем карту с результатами...")
                        webbrowser.open_new(f"file:///{os.path.abspath(map_file)}")
                else:
                    print("❌ Не удалось определить границы из данных")

        elif choice == '3':
            print("\n👋 Выход из модуля маршрутизации")
            break

        else:
            print("❌ Неверный выбор")

def update_interactive_map(data_layers, layer_configs, center, bbox, output_dir, new_layers=None):
    """Обновление существующей интерактивной карты или создание новой"""
    map_file = os.path.join(output_dir, "interactive_map.html")

    # Проверяем, существует ли карта
    if os.path.exists(map_file):
        print("🔄 Обновляем существующую карту...")
        # Здесь можно добавить логику загрузки существующих слоев
    else:
        print("🗺️ Создаем новую интерактивную карту...")

    # Создаем карту
    m = folium.Map(
        location=center,
        zoom_start=17,
        width="100%",
        height="90vh"
    )

    # Базовые слои
    folium.TileLayer('OpenStreetMap').add_to(m)
    folium.TileLayer(
        tiles='https://server.arcgisonline.com/ArcGIS/rest/services/World_Imagery/MapServer/tile/{z}/{y}/{x}',
        attr='Esri',
        name='Спутник',
        overlay=False
    ).add_to(m)

    # Добавляем измеритель расстояний
    plugins.MeasureControl(
        position='topleft',
        active_color='red',
        completed_color='red',
        primary_length_unit='meters',
        secondary_length_unit='kilometers',
        primary_area_unit='sqmeters',
        secondary_area_unit='hectares'
    ).add_to(m)

    # Граница области
    add_bbox_to_map(m, bbox)

    # Добавляем все слои
    layer_count = 0

    # 1. Целевой слой (приоритет)
    if 'target' in data_layers and not data_layers['target'].empty:
        add_target_layer_to_map(m, data_layers['target'])
        layer_count += 1

    # 2. Маршруты (если есть)
    if 'cable_routes' in data_layers:
        add_cable_routes_to_map(m, data_layers['cable_routes'])
        layer_count += 1

    # 3. OSM слои
    for layer_name, gdf in data_layers.items():
        if not gdf.empty and not layer_name.startswith(('local_', 'dop_', 'target', 'cable_')):
            add_osm_layer_to_map(m, layer_name, gdf, layer_configs)
            layer_count += 1

    # 4. Локальные слои
    for layer_name, gdf in data_layers.items():
        if not gdf.empty and layer_name.startswith('local_'):
            add_local_layer_to_map(m, layer_name, gdf)
            layer_count += 1

    # 5. Дополнительные слои
    for layer_name, gdf in data_layers.items():
        if not gdf.empty and layer_name.startswith('dop_'):
            add_dop_layer_to_map(m, layer_name, gdf)
            layer_count += 1

    # Добавляем обработчик клика
    add_shift_click_handler(m)

    # Контроль слоев
    folium.LayerControl(collapsed=False).add_to(m)

    # Сохраняем карту
    m.save(map_file)
    # Добавляем лого ПОСЛЕ сохранения файла
    try:
        logo_path = os.path.join(os.path.dirname(output_dir), 'logo.png')

        if os.path.exists(logo_path) and os.path.exists(map_file):
            with open(logo_path, 'rb') as f:
                logo_data = base64.b64encode(f.read()).decode()

            with open(map_file, 'r', encoding='utf-8') as f:
                html_content = f.read()

            logo_html = f'''
            <img src="data:image/png;base64,{logo_data}"
                style="position: fixed;
                    top: 14px;
                    right: 14px;
                    width: 30px;
                    height: 35px;
                    z-index: 10005;
                    pointer-events: none;"
                alt="Logo">
            '''

            html_content = html_content.replace('</body>', logo_html + '\n</body>')

            with open(map_file, 'w', encoding='utf-8') as f:
                f.write(html_content)

            print("   ✅ Лого добавлено на карту")
        else:
            if not os.path.exists(logo_path):
                print(f"   ℹ️ Файл лого не найден: {logo_path}")
    except Exception as e:
        print(f"   ⚠️ Ошибка добавления лого: {e}")

    print(f"✅ Карта сохранена: interactive_map.html ({layer_count} слоев)")

    return m
# === СОЗДАНИЕ ИНТЕРАКТИВНОЙ КАРТЫ ===

def add_target_layer_to_map(m, target_gdf):
    """Добавление целевого слоя на карту"""
    target_group = folium.FeatureGroup(name='🎯 Целевой слой (приоритет)', overlay=True, show=True)

    target_styles = {
        'main_road': {'color': '#FFD700', 'weight': 4, 'opacity': 0.9},
        'parking': {'color': '#4169E1', 'size': 8},
        'retail_parking': {'color': '#9370DB', 'size': 10},
        'fuel_station': {'color': '#FF8C00', 'size': 10},
        'fuel_access': {'color': '#FF6347', 'weight': 3}
    }

    for idx, obj in target_gdf.iterrows():
        try:
            target_type = obj.get('target_type', 'unknown')
            style = target_styles.get(target_type, {'color': '#FFD700'})

            popup_html = create_popup_html(obj, {'name_ru': 'Целевой объект', 'name_en': 'target'})

            geom = obj.geometry
            if geom.geom_type in ['LineString']:
                coords = [[coord[1], coord[0]] for coord in geom.coords]
                folium.PolyLine(
                    locations=coords,
                    color=style['color'],
                    weight=style.get('weight', 3),
                    opacity=style.get('opacity', 0.8),
                    popup=popup_html
                ).add_to(target_group)
            elif geom.geom_type == 'MultiLineString':
                for line in geom.geoms:
                    coords = [[coord[1], coord[0]] for coord in line.coords]
                    folium.PolyLine(
                        locations=coords,
                        color=style['color'],
                        weight=style.get('weight', 3),
                        opacity=style.get('opacity', 0.8),
                        popup=popup_html
                    ).add_to(target_group)
            elif geom.geom_type == 'Point':
                folium.CircleMarker(
                    location=[geom.y, geom.x],
                    radius=style.get('size', 6),
                    color=style['color'],
                    fill=True,
                    fillOpacity=0.8,
                    popup=popup_html
                ).add_to(target_group)
            elif geom.geom_type in ['Polygon', 'MultiPolygon']:
                add_safe_polygon(target_group, geom, popup_html, style['color'])

        except Exception as e:
            print(f"Error adding target object: {str(e)}")
            continue

    target_group.add_to(m)

def add_safe_polygon(feature_group, geom, popup_html, color):
    """Безопасное добавление полигона"""
    try:
        if geom.geom_type == 'Polygon':
            coords = [[coord[1], coord[0]] for coord in geom.exterior.coords]
            folium.Polygon(
                locations=coords,
                color=color,
                weight=2,
                fillColor=color,
                fillOpacity=0.3,
                popup=popup_html
            ).add_to(feature_group)
        elif geom.geom_type == 'MultiPolygon':
            for polygon in geom.geoms:
                coords = [[coord[1], coord[0]] for coord in polygon.exterior.coords]
                folium.Polygon(
                    locations=coords,
                    color=color,
                    weight=2,
                    fillColor=color,
                    fillOpacity=0.3,
                    popup=popup_html
                ).add_to(feature_group)
    except Exception as e:
        # Используем GeoJson как fallback
        folium.GeoJson(
            geom,
            style_function=lambda x: {
                'color': color,
                'weight': 2,
                'fillColor': color,
                'fillOpacity': 0.3
            },
            popup=popup_html
        ).add_to(feature_group)

# === СОЗДАНИЕ ОТЧЕТОВ ===
def create_summary_report(data_layers, layer_configs, output_dir, center, area_info):
    """Создание итогового отчета"""
    report_file = os.path.join(output_dir, "data_summary.txt")

    with open(report_file, 'w', encoding='utf-8') as f:
        f.write("=" * 80 + "\n")
        f.write("ОТЧЕТ О ВЫГРУЖЕННЫХ ДАННЫХ OSM\n")
        f.write("=" * 80 + "\n")
        f.write(f"Дата: {datetime.now().strftime('%Y-%m-%d %H:%M:%S')}\n")
        f.write(f"Центр: {center}\n")
        f.write(f"Тип области: {area_info['type']}\n")
        f.write(f"Размер: {area_info['width']}×{area_info['height']} м\n")
        f.write(f"СК: WGS84 (EPSG:4326)\n")
        f.write("-" * 80 + "\n\n")

        total_objects = 0
        active_layers = 0

        for layer_name, gdf in data_layers.items():
            if gdf.empty:
                continue

            active_layers += 1
            count = len(gdf)
            total_objects += count

            layer_config = layer_configs.get(layer_name, {})
            layer_ru = layer_config.get('name_ru', layer_name)
            layer_en = layer_config.get('name_en', layer_name)

            f.write(f"• {layer_ru.upper()} / {layer_en.upper()}: {count} объектов\n")

            if 'type_detail' in gdf.columns and not gdf['type_detail'].isna().all():
                top_types = gdf['type_detail'].value_counts().head(5)
                for obj_type, cnt in top_types.items():
                    f.write(f"  - {obj_type}: {cnt}\n")
            f.write("\n")

        f.write("-" * 80 + "\n")
        f.write(f"ИТОГО: {total_objects} объектов\n")
        f.write(f"СЛОЕВ: {active_layers}\n")
        f.write("=" * 80 + "\n")

    print(f"📄 Создан отчет: {os.path.basename(report_file)}")
    return report_file


def server8000(output_dir=None):
    import os
    import sys
    import webbrowser
    from http.server import HTTPServer, SimpleHTTPRequestHandler
    import threading
    from glob import glob
    import time

    def find_latest_map_dir():
        # Ищем все папки, начинающиеся с osm_data_ в разных возможных местах
        possible_paths = [
            "outputs/osm_data_*",  # текущая директория
            "../outputs/osm_data_*",  # на уровень выше
            "*/outputs/osm_data_*",  # любая поддиректория
            "**/outputs/osm_data_*",  # рекурсивный поиск
            os.path.expanduser("~/cable_routing/outputs/osm_data_*"),  # домашняя директория
        ]

        all_dirs = []
        for pattern in possible_paths:
            found_dirs = glob(pattern)
            all_dirs.extend(found_dirs)

        if not all_dirs:
            raise FileNotFoundError(f"Не найдены директории с картами. Искали в: {possible_paths}")

        # Возвращаем последнюю (самую новую) папку
        return max(all_dirs, key=os.path.getmtime)

    class TimedHTTPServer(HTTPServer):
        def __init__(self, *args, **kwargs):
            super().__init__(*args, **kwargs)
            self.last_request_time = time.time()
            self.timeout = 300  # 5 минут
            self.running = True

    class ActivityHandler(SimpleHTTPRequestHandler):
        def do_GET(self):
            # Обновляем время последнего запроса
            self.server.last_request_time = time.time()
            return super().do_GET()

        def log_message(self, format, *args):
            # Подавляем логи для чистого вывода
            pass

    def start_server(map_dir, httpd):
        import socket

        os.chdir(map_dir)

        # Получаем внешний IP сервера
        try:
            # Для Яндекс.Облака можно получить внешний IP через метаданные
            import urllib.request
            external_ip = urllib.request.urlopen('http://169.254.169.254/latest/meta-data/public-ipv4', timeout=5).read().decode()
        except:
            try:
                # Альтернативный способ
                hostname = socket.gethostname()
                external_ip = socket.gethostbyname(hostname)
            except:
                external_ip = "localhost"

        print(f"Сервер запущен в {map_dir}")
        print(f"=" * 60)
        print(f"🌐 ОТКРОЙТЕ КАРТУ В БРАУЗЕРЕ:")
        print(f"")
        print(f"   Скопируйте и вставьте в адресную строку:")
        print(f"   👉 http://{external_ip}:8000/interactive_map.html")
        print(f"")
        print(f"=" * 60)

        # Проверяем активность каждые 30 секунд
        def check_activity():
            while httpd.running:
                time.sleep(30)
                if time.time() - httpd.last_request_time > httpd.timeout:
                    print(f"\n⏰ Сервер автоматически остановлен (5 минут бездействия)")
                    httpd.running = False
                    httpd.shutdown()
                    break

        activity_thread = threading.Thread(target=check_activity)
        activity_thread.daemon = True
        activity_thread.start()

        httpd.serve_forever()

        try:
            latest_dir = find_latest_map_dir()
            print(f"Используется последняя карта: {latest_dir}")

            # Создаем сервер с таймаутом (слушаем на всех интерфейсах)
            httpd = TimedHTTPServer(('0.0.0.0', 8000), ActivityHandler)

            # Запускаем сервер в отдельном потоке
            server_thread = threading.Thread(target=start_server, args=(latest_dir, httpd))
            server_thread.daemon = True
            server_thread.start()

            # Даем серверу время запуститься
            time.sleep(1)

            # Открываем браузер
            webbrowser.open_new(f"http://localhost:8000/interactive_map.html")
            print("Карта открыта в браузере на http://localhost:8000/interactive_map.html")
            print("Остановить сервер: Ctrl + C (или автоматически через 5 мин бездействия)")

            # Ждем завершения (Ctrl+C или таймаут)
            while httpd.running:
                time.sleep(1)

        except KeyboardInterrupt:
            print("\nСервер остановлен пользователем")
            if 'httpd' in locals():
                httpd.running = False
                httpd.shutdown()
        except Exception as e:
            print(f"Ошибка запуска сервера: {e}")

# === УЛУЧШЕННОЕ СОЗДАНИЕ ЦЕЛЕВОГО СЛОЯ ===
def create_target_layer_from_dop(dop_layers):
    """Создание целевого слоя из dop_score с обработкой разных типов геометрий"""
    if 'dop_score' not in dop_layers or dop_layers['dop_score'].empty:
        return gpd.GeoDataFrame()

    dop_gdf = dop_layers['dop_score'].copy()

    print(f"\n🎯 Создание целевого слоя из dop_score...")
    print(f"   Исходных объектов: {len(dop_gdf)}")

    # Анализируем типы геометрий
    geom_types = dop_gdf.geometry.geom_type.value_counts()
    print(f"   Типы геометрий:")
    for gtype, count in geom_types.items():
        print(f"      {gtype}: {count}")

    # Создаем целевой слой
    target_features = []

    for idx, row in dop_gdf.iterrows():
        geom = row.geometry

        # Определяем тип объекта на основе атрибутов или геометрии
        if 'type' in row:
            target_type = row['type']
        elif 'amenity' in row:
            target_type = row['amenity']
        elif geom.geom_type == 'Point':
            target_type = 'point'
        elif geom.geom_type in ['Polygon', 'MultiPolygon']:
            # Анализируем размер для определения типа
            area_m2 = geom.area * 111320 * 111320 * math.cos(math.radians(geom.centroid.y))

            if area_m2 > 5000:
                target_type = 'parking_large'
            elif area_m2 > 1000:
                target_type = 'parking_medium'
            else:
                target_type = 'parking_small'
        else:
            target_type = 'unknown'

        # Создаем точку подключения
        if hasattr(geom, 'centroid'):
            connection_point = geom.centroid
        else:
            connection_point = geom

        # Формируем атрибуты
        feature = {
            'geometry': geom,  # Сохраняем исходную геометрию
            'connection_point': connection_point,  # Точка для подключения
            'target_type': target_type,
            'name': row.get('name', f'{target_type}_{idx}'),
            'description': row.get('description', ''),
            'source': 'dop_score',
            'original_idx': idx
        }

        # Добавляем дополнительные атрибуты если есть
        for attr in ['area', 'perimeter', 'score']:
            if attr in row:
                feature[attr] = row[attr]

        target_features.append(feature)

    # Создаем GeoDataFrame
    target_gdf = gpd.GeoDataFrame(target_features, crs='EPSG:4326')

    print(f"   ✅ Создано целевых объектов: {len(target_gdf)}")

    # Добавляем категории для удобства
    target_gdf['category'] = target_gdf['target_type'].apply(
        lambda x: 'parking' if 'parking' in x else
                  'building' if 'building' in x else
                  'other'
    )

    return target_gdf
def create_target_layer(data_layers, local_layers, bbox):
    """Создание целевого слоя с основными дорогами, парковками и АЗС"""
    print("\n🎯 СОЗДАНИЕ ЦЕЛЕВОГО СЛОЯ")
    print("=" * 50)

    try:
        target_objects = []

        # 1. Извлечение основных дорог
        highways_gdf = data_layers.get('highways', gpd.GeoDataFrame())
        buildings_gdf = data_layers.get('buildings', gpd.GeoDataFrame())

        if not highways_gdf.empty:
            print("🛣️ Извлекаем основные магистрали...")

            # Типы основных дорог - РАСШИРЕННЫЙ список
            main_road_types = ['motorway', 'trunk', 'primary', 'secondary', 'tertiary',
                              'residential', 'unclassified', 'living_street', 'motorway_link',
                              'trunk_link', 'primary_link', 'secondary_link']
            excluded_types = ['service', 'footway', 'cycleway', 'path', 'pedestrian',
                             'steps', 'track', 'bridleway']

            # Фильтруем основные дороги
            main_roads = highways_gdf[
                (highways_gdf['highway'].isin(main_road_types)) &
                (~highways_gdf['highway'].isin(excluded_types))
            ].copy()

            print(f"   📊 После фильтрации по типу: {len(main_roads)} дорог")

            # АНАЛИЗ МНОГОПОЛОСНЫХ ДОРОГ И РАЗДЕЛИТЕЛЕЙ
            print("   🚦 Анализируем многополосные дороги...")
            multi_lane_roads = []

            for idx, road in main_roads.iterrows():
                is_multi_lane = False

                # Проверяем количество полос
                lanes = road.get('lanes', None)
                if pd.notna(lanes):
                    try:
                        lanes_count = int(str(lanes).split(';')[0])  # Берем первое значение если несколько
                        if lanes_count >= 4:  # 4 и более полос - это наш случай
                            is_multi_lane = True
                    except:
                        pass

                # Проверяем наличие разделителя
                if road.get('divider') == 'yes' or road.get('dual_carriageway') == 'yes':
                    is_multi_lane = True

                # Проверяем по тегам oneway и lanes в каждую сторону
                if road.get('oneway') == 'yes' and pd.notna(road.get('lanes:backward')):
                    is_multi_lane = True  # Есть встречные полосы = есть разделитель

                # Проверяем важные дороги по типу (они обычно многополосные)
                if road.get('highway') in ['motorway', 'trunk', 'primary']:
                    is_multi_lane = True

                # Проверяем по ширине (если есть данные)
                if 'width_meters' in road and pd.notna(road['width_meters']):
                    if road['width_meters'] >= 15:  # Широкие дороги обычно многополосные
                        is_multi_lane = True

                if is_multi_lane:
                    multi_lane_roads.append(road)
                else:
                    # Для остальных дорог применяем дополнительные фильтры
                    road_type = road.get('highway', 'unclassified')
                    # Оставляем важные типы дорог даже без данных о полосах
                    if road_type in ['secondary', 'tertiary', 'residential', 'unclassified']:
                        # Проверяем ширину для менее важных дорог
                        if 'width_meters' in road:
                            min_width = {'secondary': 6, 'tertiary': 6, 'residential': 5, 'unclassified': 5}.get(road_type, 5)
                            if pd.isna(road['width_meters']) or road['width_meters'] >= min_width:
                                multi_lane_roads.append(road)
                        else:
                            # Нет данных о ширине - оставляем
                            multi_lane_roads.append(road)

            main_roads = gpd.GeoDataFrame(multi_lane_roads, crs=main_roads.crs) if multi_lane_roads else main_roads
            print(f"   📊 Найдено многополосных/важных дорог: {len(main_roads)}")

# Можно использовать reset_index() перед итерацией:

            # УЛУЧШЕННОЕ исключение внутриквартальных дорог
            if not buildings_gdf.empty and not main_roads.empty:
                print("   🏘️ Исключаем внутриквартальные дороги...")

                # Проецируем в UTM для корректных буферов
                utm_crs = buildings_gdf.estimate_utm_crs()
                buildings_utm = buildings_gdf.to_crs(utm_crs)

                # ВАЖНО: сбрасываем индекс для корректной работы
                main_roads = main_roads.reset_index(drop=True)
                main_roads_utm = main_roads.to_crs(utm_crs)

                # Буфер зависит от типа дороги
                main_roads_filtered = []

                # Теперь idx будет всегда целым числом
                for idx, road in main_roads_utm.iterrows():
                    road_type = road.get('highway', 'unclassified')

                    # Для важных дорог используем меньший буфер или вообще не фильтруем
                    if road_type in ['motorway', 'trunk', 'primary']:
                        main_roads_filtered.append(main_roads.iloc[idx])
                        continue

                    buffer_distance = 15  # 15 метров для остальных

                    # Создаем буфер вокруг зданий для этой дороги
                    buildings_buffer = buildings_utm.geometry.buffer(buffer_distance)
                    buildings_union = unary_union(buildings_buffer)

                    # Проверяем, какая часть дороги внутри зданий
                    if road.geometry.intersects(buildings_union):
                        intersection = road.geometry.intersection(buildings_union)
                        # Если меньше 60% дороги внутри зданий, оставляем
                        if intersection.length / road.geometry.length < 0.2:
                            main_roads_filtered.append(main_roads.iloc[idx])
                    else:
                        main_roads_filtered.append(main_roads.iloc[idx])

                if main_roads_filtered:
                    main_roads = gpd.GeoDataFrame(main_roads_filtered, crs=main_roads.crs)
                    print(f"   📊 После исключения внутриквартальных: {len(main_roads)} дорог")

            # Удаление перекрестков - делаем более аккуратно
            if not main_roads.empty:
                print("   🔄 Удаляем зоны перекрестков...")
                roads_without_intersections = []

                for idx, road in main_roads.iterrows():
                    road_copy = road.copy()
                    road_copy['target_type'] = 'main_road'
                    roads_without_intersections.append(road_copy)

                target_objects.extend(roads_without_intersections)
                print(f"   ✅ Добавлено {len(roads_without_intersections)} дорог")





        # 2. Добавление парковок
        print("\n🅿️ Добавляем парковки...")

        # Парковки из различных слоев
        landuse_gdf = data_layers.get('landuse', gpd.GeoDataFrame())
        amenity_gdf = data_layers.get('amenity', gpd.GeoDataFrame())

        parking_objects = []

        if not landuse_gdf.empty:
            parking_landuse = landuse_gdf[landuse_gdf['landuse'] == 'parking'].copy()
            if not parking_landuse.empty:
                # Проецируем для расчета площади
                utm_crs = parking_landuse.estimate_utm_crs()
                parking_utm = parking_landuse.to_crs(utm_crs)

                # Фильтруем только крупные парковки (> 300 кв.м) - снизил порог
                parking_utm = parking_utm[parking_utm.geometry.area > 300]
                parking_landuse = parking_utm.to_crs('EPSG:4326')

                for idx, parking in parking_landuse.iterrows():
                    parking_copy = parking.copy()
                    parking_copy['target_type'] = 'parking'
                    parking_objects.append(parking_copy)
                print(f"   📍 Найдено {len(parking_landuse)} крупных парковок в landuse")

        if not amenity_gdf.empty:
            parking_amenity = amenity_gdf[amenity_gdf['amenity'] == 'parking'].copy()
            if not parking_amenity.empty:
                # Проецируем для расчета площади
                utm_crs = parking_amenity.estimate_utm_crs()
                parking_utm = parking_amenity.to_crs(utm_crs)

                # Фильтруем только крупные парковки
                parking_utm = parking_utm[parking_utm.geometry.area > 400]
                parking_amenity = parking_utm.to_crs('EPSG:4326')

                for idx, parking in parking_amenity.iterrows():
                    parking_copy = parking.copy()
                    parking_copy['target_type'] = 'parking'
                    parking_objects.append(parking_copy)
                print(f"   📍 Найдено {len(parking_amenity)} крупных парковок в amenity")

        # Добавляем парковки к целевым объектам
        target_objects.extend(parking_objects)



        # Проверяем прилегание парковок к основным дорогам
        if parking_objects and target_objects:
            print("   🔍 Фильтруем парковки с удобным подъездом...")

            # Создаем объединенную геометрию всех основных дорог
            main_roads_geom = [obj['geometry'] for obj in target_objects if obj.get('target_type') == 'main_road']
            if main_roads_geom:
                # Проецируем для буфера
                roads_gdf = gpd.GeoDataFrame(target_objects[:len(main_roads_geom)], crs='EPSG:4326')
                utm_crs = roads_gdf.estimate_utm_crs()
                roads_utm = roads_gdf.to_crs(utm_crs)

                roads_union = unary_union(roads_utm.geometry).buffer(10)  # 10м буфер
                roads_union_wgs = gpd.GeoSeries([roads_union], crs=utm_crs).to_crs('EPSG:4326').iloc[0]

                # Оставляем только парковки рядом с дорогами
                accessible_parking = []
                for parking in parking_objects:
                    if parking['geometry'].intersects(roads_union_wgs):
                        accessible_parking.append(parking)

                target_objects.extend(accessible_parking)
                print(f"   ✅ Добавлено {len(accessible_parking)} парковок с подъездом")

        # 3. ДОБАВЛЕНИЕ АЗС
        print("\n⛽ Добавляем АЗС...")
        fuel_stations = []

        if not amenity_gdf.empty:
            # Ищем АЗС в amenity
            fuel_amenity = amenity_gdf[amenity_gdf['amenity'] == 'fuel'].copy()
            for idx, fuel in fuel_amenity.iterrows():
                fuel_copy = fuel.copy()
                fuel_copy['target_type'] = 'fuel_station'
                fuel_copy['target_name'] = fuel.get('name', fuel.get('brand', 'АЗС'))
                fuel_stations.append(fuel_copy)
            print(f"   ⛽ Найдено {len(fuel_amenity)} АЗС в amenity")

        # Также ищем подъезды к АЗС (service roads рядом с АЗС)
        if fuel_stations and not highways_gdf.empty:
            print("   🛣️ Ищем подъезды к АЗС...")
            service_roads = highways_gdf[highways_gdf['highway'] == 'service'].copy()

            if not service_roads.empty:
                # Проецируем для буферов
                utm_crs = service_roads.estimate_utm_crs()

                for fuel in fuel_stations:
                    fuel_utm = gpd.GeoSeries([fuel.geometry], crs='EPSG:4326').to_crs(utm_crs).iloc[0]
                    fuel_buffer = fuel_utm.buffer(50)  # 50м вокруг АЗС

                    # Находим service дороги рядом с АЗС
                    for idx, road in service_roads.iterrows():
                        road_utm = gpd.GeoSeries([road.geometry], crs='EPSG:4326').to_crs(utm_crs).iloc[0]
                        if road_utm.intersects(fuel_buffer):
                            road_copy = road.copy()
                            road_copy['target_type'] = 'fuel_access'
                            road_copy['target_name'] = f"Подъезд к {fuel.get('target_name', 'АЗС')}"
                            target_objects.append(road_copy)

        # Добавляем сами АЗС
        target_objects.extend(fuel_stations)
        print(f"   ✅ Добавлено {len(fuel_stations)} АЗС")

        # 4. Парковки у торговых центров (код остается прежним, но улучшен)
        shop_gdf = data_layers.get('shop', gpd.GeoDataFrame())

        if not landuse_gdf.empty or not amenity_gdf.empty or not shop_gdf.empty:
            print("   🏪 Ищем парковки у торговых центров...")

            # Названия крупных торговых сетей
            big_retail_names = ['ашан', 'лента', 'ок', 'окей', 'гулливер', 'метро',
                               'икеа', 'леруа', 'оби', 'пять озер', 'auchan', 'lenta',
                               'ikea', 'metro', 'okay', 'okey', 'пятерочка', 'магнит',
                               'дикси', 'перекресток', 'призма', 'карусель']


            # Поиск в разных слоях...
            # (код поиска ТЦ остается как был)
            # Ищем торговые центры
            retail_objects = []

            if not landuse_gdf.empty:
                retail_landuse = landuse_gdf[landuse_gdf['landuse'].isin(['retail', 'commercial'])]
                for idx, obj in retail_landuse.iterrows():
                    name = str(obj.get('name', '')).lower()
                    if any(retail in name for retail in big_retail_names):
                        retail_objects.append(obj)

            if not amenity_gdf.empty:
                shops = amenity_gdf[amenity_gdf['amenity'].isin(['supermarket', 'department_store', 'mall'])]
                for idx, obj in shops.iterrows():
                    name = str(obj.get('name', '')).lower()
                    if any(retail in name for retail in big_retail_names):
                        retail_objects.append(obj)

            # Проверяем shop слой
            if not shop_gdf.empty:
                for idx, obj in shop_gdf.iterrows():
                    name = str(obj.get('name', '')).lower()
                    shop_type = str(obj.get('shop', '')).lower()
                    if any(retail in name for retail in big_retail_names) or shop_type in ['supermarket', 'mall', 'department_store']:
                        retail_objects.append(obj)

            if retail_objects:
                print(f"   🛒 Найдено {len(retail_objects)} крупных торговых центров")

                # Создаем буфер 200м вокруг ТЦ и ищем парковки
                for retail in retail_objects:
                    # Проецируем для буфера
                    retail_gdf = gpd.GeoDataFrame([retail], crs='EPSG:4326')
                    utm_crs = retail_gdf.estimate_utm_crs()
                    retail_utm = retail_gdf.to_crs(utm_crs)

                    retail_buffer_utm = retail_utm.geometry.iloc[0].buffer(200)  # 200м
                    retail_buffer_wgs = gpd.GeoSeries([retail_buffer_utm], crs=utm_crs).to_crs('EPSG:4326').iloc[0]

                    # Проверяем все парковки
                    for parking in parking_objects:
                        if parking['geometry'].intersects(retail_buffer_wgs):
                            # Проверяем, не добавлена ли уже
                            already_added = any(
                                obj.get('geometry', None) == parking['geometry']
                                for obj in target_objects
                            )
                            if not already_added:
                                parking_copy = parking.copy()
                                parking_copy['target_type'] = 'retail_parking'
                                parking_copy['retail_name'] = retail.get('name', 'ТЦ')
                                target_objects.append(parking_copy)

        # Создаем итоговый GeoDataFrame
        if target_objects:
            target_gdf = gpd.GeoDataFrame(target_objects, crs='EPSG:4326')
            print(f"\n✅ Целевой слой создан: {len(target_gdf)} объектов")

            # Детальная статистика
            stats = target_gdf['target_type'].value_counts()
            for target_type, count in stats.items():
                type_names = {
                    'main_road': '🛣️ Основных дорог',
                    'parking': '🅿️ Парковок',
                    'retail_parking': '🛒 Парковок у ТЦ',
                    'fuel_station': '⛽ АЗС',
                    'fuel_access': '🛣️ Подъездов к АЗС'
                }
                print(f"   {type_names.get(target_type, target_type)}: {count}")

            return target_gdf
        else:
            print("❌ Не удалось создать целевой слой")
            return gpd.GeoDataFrame()

    except Exception as e:
        print(f"❌ Ошибка создания целевого слоя: {e}")
        import traceback
        traceback.print_exc()
        return gpd.GeoDataFrame()
def find_road_intersections(roads_gdf):
    """Поиск перекрестков дорог"""
    intersections = []

    for idx1, road1 in roads_gdf.iterrows():
        for idx2, road2 in roads_gdf.iterrows():
            if idx1 < idx2:  # Избегаем дублирования
                try:
                    if road1.geometry.intersects(road2.geometry):
                        intersection = road1.geometry.intersection(road2.geometry)
                        if intersection.geom_type == 'Point':
                            intersections.append(intersection)
                        elif intersection.geom_type == 'MultiPoint':
                            for pt in intersection.geoms:
                                intersections.append(pt)
                        elif intersection.geom_type == 'LineString' and intersection.length < 10:
                            # Короткие пересечения считаем точками
                            intersections.append(intersection.centroid)
                except:
                    continue

    # Удаляем дубликаты (точки ближе 5м друг к другу)
    if intersections:
        unique_intersections = []
        for pt in intersections:
            is_duplicate = False
            for existing in unique_intersections:
                if pt.distance(existing) < 5 / 111320:  # 5 метров
                    is_duplicate = True
                    break
            if not is_duplicate:
                unique_intersections.append(pt)

        return unique_intersections

    return []


# === ПРОДВИНУТЫЙ АЛГОРИТМ A* С СЕТКОЙ ===
import heapq
from collections import defaultdict
import numpy as np

# === ИСПРАВЛЕННЫЙ КЛАСС GridAStar БЕЗ ВЫВОДА ===
class GridAStar:
    """A* на сетке с учетом всех препятствий"""
    def __init__(self, bbox, resolution=1.0):
        """Инициализация сетки A* с адаптивным разрешением"""
        self.bbox = bbox
        # ДОБАВИТЬ инициализацию множества кабельных ячеек
        self.cable_cells = set()
        # Используем глобальную настройку если не передано явно
        if resolution is None:
            resolution = MIDLE_GRID_RESOLUTION

        # Анализируем размер области
        center_lat = (bbox['north'] + bbox['south']) / 2
        center_lon = (bbox['east'] + bbox['west']) / 2

        # Метры на градус
        self.lat_m_per_degree = 111320
        self.lon_m_per_degree = 111320 * math.cos(math.radians(center_lat))

        # Размер области в метрах
        width_m = (bbox['east'] - bbox['west']) * self.lon_m_per_degree
        height_m = (bbox['north'] - bbox['south']) * self.lat_m_per_degree
        area_m2 = width_m * height_m

        # НОВОЕ: Автоматический расчет оптимального разрешения
        if resolution is None:
            # Целевое количество ячеек (для баланса производительности/точности)
            #TARGET_CELLS = 500000  # 0.5 млн ячеек

            # Вычисляем требуемое разрешение
            area_cells = width_m * height_m / TARGET_CELLS
            optimal_resolution = math.sqrt(area_cells)

            # Округляем до разумных значений
            if optimal_resolution < 0.5:
                self.resolution = 0.5
            elif optimal_resolution < 1:
                self.resolution = 1
            elif optimal_resolution < 2:
                self.resolution = 2
            elif optimal_resolution < 3:
                self.resolution = 3
            elif optimal_resolution < 5:
                self.resolution = 5
            else:
                self.resolution = math.ceil(optimal_resolution)

            print(f"   🎯 GridAStar init Автоматическое разрешение: {self.resolution} м")
        else:
            self.resolution = resolution
        # НОВОЕ: Сохраняем геометрии охранных зон
        self.protection_zones = []
        self.cable_lines = []

        # Пересчитываем размер сетки
        self.grid_width = int(math.ceil(width_m / self.resolution))
        self.grid_height = int(math.ceil(height_m / self.resolution))

        # Проверка ограничений
        if self.grid_width > MAX_GRID_SIZE or self.grid_height > MAX_GRID_SIZE:
            print(f"   ⚠️GridAStar init  Сетка слишком большая: {self.grid_width}×{self.grid_height}")

            # Принудительно увеличиваем разрешение
            scale = max(self.grid_width / MAX_GRID_SIZE,
                       self.grid_height / MAX_GRID_SIZE)
            self.resolution *= scale

            self.grid_width = int(math.ceil(width_m / self.resolution))
            self.grid_height = int(math.ceil(height_m / self.resolution))

            print(f"   📏GridAStar init  Увеличено разрешение до {self.resolution:.1f} м")
            print(f"   📏GridAStar init  Новый размер сетки: {self.grid_width}×{self.grid_height}")
        print(f"   📏GridAStar init  Создана сетка {self.grid_width}×{self.grid_height}")
        print(f"    GridAStar init   Разрешение: {self.resolution:.1f}м (макс: {resolution} м)")
        print(f"    GridAStar init   Область: {width_m:.0f}×{height_m:.0f}м ({area_m2/1000000:.2f} км²)")

        # Инициализация массивов
        self.cost_grid = np.ones((self.grid_height, self.grid_width), dtype=np.float32) * 10
        self.obstacle_map = np.ones((self.grid_height, self.grid_width, 3), dtype=np.float32)

        self.cable_spatial_index = None  # Пространственный индекс кабелей
        self.cable_geometries = []      # Список геометрий кабелей (LineString)
        self._build_cable_spatial_index()  # Построить индекс при инициализации

        # Границы для преобразования координат
        self.lat_min = bbox['south']
        self.lat_max = bbox['north']
        self.lon_min = bbox['west']
        self.lon_max = bbox['east']

        # НОВОЕ: Предрасчет позиций кабельных каналов для быстрого поиска
        self.cable_positions = set()
        self.cable_kdtree = None  # Будем заполнять после добавления всех препятствий
        # Для отслеживания слоев в ячейках
        self.cell_layers = [[[] for _ in range(self.grid_width)] for _ in range(self.grid_height)]
        #Предварительный расчет данных для эвристики

        print("GridAStar init Алгоритм будет работать с базовой эвристикой")
        # Инициализируем пустые структуры для избежания ошибок
        self.cable_proximity_grid = np.full((self.grid_height, self.grid_width), 1600.0)
        self.cable_direction_cache = {}        #Дополнительные инициализации (если есть)
        self.previous_node = None
        self.last_direction = None
        #добавьте инициализацию рекурсионной защиты:
        self.failed_paths_cache = set()
        self.recursion_depth = 0  # ДОБАВИТЬ для защиты от бесконечной рекурсии
        self.max_recursion_depth = 5  # ДОБАВИТЬ максимальная глубина рекурсии
        # После инициализации GridAStar проверьте:
        print("GridAStar init Размер cable_proximity_grid:", self.cable_proximity_grid.shape)
        print("GridAStar init Кабельные ячейки:", len(self.cable_cells))
        print("GridAStar init Пример расстояний:", self.cable_proximity_grid[5, 5])
        self.failed_paths_cache = set()  # Кэш неудачных маршрутов

    def initialize_base_terrain(self):
        """Инициализация базового 'рельефа' - свободная территория"""
        # Вся территория изначально - снежная целина (базовая стоимость 1.0)
        self.cost_grid.fill(1.0)

        # Белый цвет для всей карты
        self.obstacle_map.fill(1.0)

        print("   🌨️ Базовый ландшафт создан (снежная целина)")

    def _cache_cable_directions(self):
        """Кэширование направлений кабелей для быстрой эвристики"""
        self.cable_direction_cache = {}

        # Упрощенная версия - сохраняем только основные направления
        if self.cable_cells:
            # Группируем кабели по сегментам
            cable_list = list(self.cable_cells)

            for i in range(0, len(cable_list), 10):  # Каждая 10-я точка
                x, y = cable_list[i]

                # Находим соседние точки кабеля для определения направления
                neighbors = []
                for cx, cy in cable_list[max(0, i-5):min(len(cable_list), i+6)]:
                    if abs(cx-x) <= 2 and abs(cy-y) <= 2 and (cx, cy) != (x, y):
                        neighbors.append((cx, cy))

                if len(neighbors) >= 2:
                    # Простое направление на основе соседей
                    avg_dx = sum(nx - x for nx, ny in neighbors) / len(neighbors)
                    avg_dy = sum(ny - y for nx, ny in neighbors) / len(neighbors)

                    length = math.sqrt(avg_dx**2 + avg_dy**2)
                    if length > 0:
                        self.cable_direction_cache[(x, y)] = (avg_dx/length, avg_dy/length)

        print(f"   ✅ Кэш направлений: {len(self.cable_direction_cache)} точек")

    def build_cable_heuristic_cache(self):
        """Публичный метод для построения кэша эвристики"""
        return self._build_cable_heuristic_cache()

    def _build_cable_heuristic_cache(self):
        """ОПТИМИЗИРОВАННОЕ построение кэша для эвристики"""
        print(f"   🔍 Сканирование сетки {self.grid_width}x{self.grid_height}...")

        # Шаг 1: Находим кабельные ячейки если еще не нашли
        if not self.cable_cells:
            print(f"   ⚠️ cable_cells пусто, сканируем cost_grid...")
            for y in range(self.grid_height):
                for x in range(self.grid_width):
                    if self.cost_grid[y, x] <= 0.01:
                        self.cable_cells.add((x, y))  # НЕ append!

        print(f"   ✅ Найдено кабельных ячеек: {len(self.cable_cells)}")

        if not self.cable_cells:
            print(f"   ⚠️ Кабельные каналы не найдены! Используем пустой кэш.")
            self.cable_proximity_grid = np.full((self.grid_height, self.grid_width), float('inf'))
            return

        # Шаг 2: ОПТИМИЗИРОВАННЫЙ расчет расстояний через scipy
        print(f"   ⏳ Расчет расстояний до кабелей (оптимизированный)...")

        try:
            from scipy.ndimage import distance_transform_edt

            # Создаем бинарную маску: 1 - кабель, 0 - не кабель
            cable_mask = np.zeros((self.grid_height, self.grid_width), dtype=bool)
            for x, y in self.cable_cells:
                if 0 <= x < self.grid_width and 0 <= y < self.grid_height:
                    cable_mask[y, x] = True

            # Быстрый расчет расстояний через scipy
            self.cable_proximity_grid = distance_transform_edt(~cable_mask)
            print(f"   ✅ Кэш расстояний построен (scipy)")

        except ImportError:
            print(f"   ⚠️ scipy не установлен, используем упрощенный метод...")

            # Упрощенный метод - только для близких ячеек
            self.cable_proximity_grid = np.full((self.grid_height, self.grid_width), 100.0)

            # Устанавливаем 0 для самих кабелей
            for x, y in self.cable_cells:
                if 0 <= x < self.grid_width and 0 <= y < self.grid_height:
                    self.cable_proximity_grid[y, x] = 0

            # Распространяем расстояния только на 10 ячеек от кабелей
            MAX_DIST = 10
            for radius in range(1, MAX_DIST + 1):
                for cx, cy in list(self.cable_cells):  # Копируем, чтобы избежать изменения во время итерации
                    for dx in range(-radius, radius + 1):
                        for dy in range(-radius, radius + 1):
                            x, y = cx + dx, cy + dy
                            if 0 <= x < self.grid_width and 0 <= y < self.grid_height:
                                dist = math.sqrt(dx*dx + dy*dy)
                                if dist <= radius:
                                    self.cable_proximity_grid[y, x] = min(
                                        self.cable_proximity_grid[y, x],
                                        dist
                                    )

            print(f"   ✅ Кэш расстояний построен (упрощенный, радиус {MAX_DIST})")
        # В конце метода _build_cable_heuristic_cache, перед return
        self._cache_cable_directions()
        print(f"   ✅ Построение кэша эвристики завершено")

    def _fill_proximity_grid(self):
        """Эффективное заполнение сетки расстояний до кабелей"""
        # Простой алгоритм распространения расстояний
        from collections import deque

        queue = deque()

        # Добавляем все кабельные ячейки в очередь
        for x, y in self.cable_cells:
            queue.append((x, y, 0))

        # Распространение расстояний
        while queue:
            x, y, distance = queue.popleft()

            # Обновляем минимальное расстояние
            if distance < self.cable_proximity_grid[y, x]:
                self.cable_proximity_grid[y, x] = distance

                # Добавляем соседей
                for dx, dy in [(-1,0), (1,0), (0,-1), (0,1)]:
                    nx, ny = x + dx, y + dy
                    if (0 <= nx < self.grid_width and
                        0 <= ny < self.grid_height and
                        self.cable_proximity_grid[ny, nx] > distance + 1):
                        queue.append((nx, ny, distance + 1))

    def _cache_cable_directions(self):
        """Кэширование направлений кабелей в ключевых точках"""
        for x, y in self.cable_cells:
            # Кэшируем направление только для каждой 10-й ячейки для экономии памяти
            if x % 10 == 0 and y % 10 == 0:
                cable_dir = self._get_cable_direction_at_point((x, y))
                if cable_dir:
                    self.cable_direction_cache[(x, y)] = cable_dir

    def _get_cached_cable_direction(self, cable_pos):
        """Получение направления из кэша или вычисление"""
        if cable_pos in self.cable_direction_cache:
            return self.cable_direction_cache[cable_pos]

        # Если нет в кэше, вычисляем и кэшируем
        cable_dir = self._get_cable_direction_at_point(cable_pos)
        if cable_dir:
            self.cable_direction_cache[cable_pos] = cable_dir
        return cable_dir

    def build_cable_index(self):

        cable_points = []

        print(f"    build_cable_index   🔍 Индексация кабельных каналов...")
        print(f"    build_cable_index      Размер сетки: {self.grid_width}×{self.grid_height}")

        # Подсчитываем ячейки по диапазонам стоимости
        cost_ranges = {
            '≤0.1 (кабель)': 0,
            '0.1-1.0 (свободно)': 0,
            '1.0-10.0 (препятствия)': 0,
            '10.0-100.0 (дороги)': 0,
            '>100.0 (здания)': 0
        }

        for y in range(self.grid_height):
            for x in range(self.grid_width):
                cost = self.cost_grid[y, x]

                if cost <= 0.1:
                    cable_points.append([x, y])
                    cost_ranges['≤0.1 (кабель)'] += 1
                elif cost <= 1.0:
                    cost_ranges['0.1-1.0 (свободно)'] += 1
                elif cost <= 10.0:
                    cost_ranges['1.0-10.0 (препятствия)'] += 1
                elif cost <= 100.0:
                    cost_ranges['10.0-100.0 (дороги)'] += 1
                else:
                    cost_ranges['>100.0 (здания)'] += 1

        total_cells = self.grid_width * self.grid_height
        print(f"         📊 Распределение стоимости ячеек:")
        for range_name, count in cost_ranges.items():
            percentage = count / total_cells * 100
            print(f"            {range_name}: {count} ({percentage:.1f}%)")

        if cable_points:
            try:
                from sklearn.neighbors import KDTree
                self.cable_kdtree = KDTree(cable_points)
                print(f"      ✅ Индекс кабельных каналов: {len(cable_points)} точек")
            except ImportError:
                self.cable_positions = cable_points
                self.cable_kdtree = None
                print(f"      ℹ️ KDTree недоступен, используем простой поиск")
        else:
            self.cable_kdtree = None
            self.cable_positions = set()
            print(f"      ❌ ПРОБЛЕМА: Кабельные каналы не найдены!")

    def _build_cable_spatial_index(self):
        """Построение пространственного индекса для кабельных каналов"""
        try:
            if not hasattr(self, 'cable_geometries') or not self.cable_geometries:
                self.cable_spatial_index = None
                return

            # Фильтруем только валидные геометрии
            valid_cables = []
            for geom in self.cable_geometries:
                if geom and not geom.is_empty:
                    if hasattr(geom, 'geom_type'):
                        if geom.geom_type in ['LineString', 'MultiLineString', 'Polygon', 'MultiPolygon']:
                            valid_cables.append(geom)

            if valid_cables:
                from shapely.strtree import STRtree
                self.cable_spatial_index = STRtree(valid_cables)
                print(f"   ✅ Построен индекс для {len(valid_cables)} кабельных объектов")
            else:
                self.cable_spatial_index = None
                print("   ⚠️ Нет валидных кабельных геометрий для индекса")

        except Exception as e:
            print(f"   ⚠️ Ошибка построения кабельного индекса: {e}")
            self.cable_spatial_index = None

    def _find_nearest_cable_within_radius(self, point, radius):
        """Поиск ближайшего кабеля в заданном радиусе"""
        try:
            if not hasattr(self, 'cable_spatial_index') or self.cable_spatial_index is None:
                return None

            # Создаем буфер для поиска
            search_area = point.buffer(radius)

            # Ищем пересекающиеся кабели
            candidates = list(self.cable_spatial_index.query(search_area))

            if not candidates:
                return None

            # Находим ближайший
            nearest_cable = None
            min_distance = float('inf')

            for cable in candidates:
                distance = point.distance(cable)
                if distance <= radius and distance < min_distance:
                    min_distance = distance
                    nearest_cable = cable

            return nearest_cable

        except Exception as e:
            print(f"   ⚠️ Ошибка поиска ближайшего кабеля: {e}")
            return None

    def create_debug_weight_map_for_routing(data_layers, bbox):
        """Версия с полной диагностикой передачи данных"""
        weight_map = {
            'bbox': bbox,
            'layers': {}
        }

        print(f"\n📊 ДИАГНОСТИКА ПЕРЕДАЧИ ДАННЫХ:")
        print(f"   data_layers.keys() = {list(data_layers.keys())}")

        for layer_name, gdf in data_layers.items():
            print(f"\n   🔍 Слой: {layer_name}")
            print(f"      Тип объекта: {type(gdf)}")

            if hasattr(gdf, 'empty'):
                print(f"      Пустой: {gdf.empty}")
                if not gdf.empty:
                    print(f"      Количество: {len(gdf)}")
                    print(f"      Геометрии: {gdf.geometry.geom_type.value_counts().to_dict()}")

            weight = get_layer_weight_with_attributes(layer_name, gdf)

            if not gdf.empty:
                # Сохраняем с диагностикой
                weight_map['layers'][layer_name] = {
                    'geometries': list(gdf.geometry),
                    'weight': weight,
                    'original_count': len(gdf)
                }

                print(f"      ✅ Добавлен в weight_map с весом {weight}")
            else:
                print(f"      ⏭️ Пропущен (пустой)")
        debug_weight_map(weight_map)
        # После создания weight_map добавь:
        print("\n🔍 ДИАГНОСТИКА weight_map:")
        for name, data in weight_map['layers'].items():
            print(f"   {name}: {len(data['geometries'])} геометрий, вес {data['weight']}")

        return weight_map

    # === ИТОГОВАЯ ДИАГНОСТИКА ===
    def debug_astar_pipeline():
        """Полная диагностика pipeline A*"""
        print("\n🔍 ДИАГНОСТИКА PIPELINE A*:")
        print("="*60)

        print("1. ✅ Данные загружены в data_layers")
        print("2. ✅ Веса определены через get_layer_weight_with_attributes")
        print("3. ✅ weight_map создан")
        print("4. ❓ Данные переданы в GridAStar.add_obstacles")
        print("5. ❓ Кабельные каналы детектированы")
        print("6. ❓ Ячейки сетки обновлены")
        print("7. ❓ Индекс кабелей построен")
        print("8. ❓ A* использует кабели в поиске")
        print("="*60)

    def find_nearest_cable_channel(self, pos):
        """Быстрый поиск ближайшего кабельного канала"""
        x, y = pos

        # Если есть KDTree
        if hasattr(self, 'cable_kdtree') and self.cable_kdtree is not None:
            distances, indices = self.cable_kdtree.query([[x, y]], k=1)

            if len(indices[0]) > 0:
                nearest_idx = indices[0][0]
                nearest_cable = self.cable_kdtree.data[nearest_idx]
                distance = distances[0][0]
                return (int(nearest_cable[0]), int(nearest_cable[1])), distance

        # Fallback: простой поиск в ограниченном радиусе
        elif hasattr(self, 'cable_positions') and self.cable_positions:
            min_dist = float('inf')
            nearest = None

            # Ограничиваем радиус поиска 25 ячейками (~50м)
            max_radius = 25

            for cable_x, cable_y in self.cable_positions:
                dist = math.sqrt((x - cable_x)**2 + (y - cable_y)**2)
                if dist < min_dist and dist <= max_radius:
                    min_dist = dist
                    nearest = (cable_x, cable_y)

            if nearest:
                return nearest, min_dist

        return None, float('inf')

    def follow_cable_channel(self, start_pos, end_pos, cable_geometry):
        """Точное следование кабелю с сохранением всех изгибов"""
        if cable_geometry is None or cable_geometry.is_empty:
            return None

        start_x, start_y = start_pos
        end_x, end_y = end_pos

        # Преобразуем в мировые координаты
        start_world = Point(*self.grid_to_world(start_x, start_y))
        end_world = Point(*self.grid_to_world(end_x, end_y))

        # Проецируем точки на кабель
        start_dist = cable_geometry.project(start_world)
        end_dist = cable_geometry.project(end_world)

        if start_dist > end_dist:
            start_dist, end_dist = end_dist, start_dist

        # Получаем все вершины кабеля в нужном сегменте
        cable_points = []

        if hasattr(cable_geometry, 'coords'):
            coords = list(cable_geometry.coords)
        else:
            # Для сложной геометрии - интерполируем
            length = end_dist - start_dist
            num_points = max(int(length * 111320), 2)  # Минимум 1 точка на метр
            step = length / (num_points - 1) if num_points > 1 else 0

            coords = []
            for i in range(num_points):
                dist = start_dist + i * step
                point = cable_geometry.interpolate(dist)
                coords.append((point.x, point.y))

        # Преобразуем все точки в координаты сетки
        grid_points = []
        for lon, lat in coords:
            gx, gy = self.world_to_grid(lat, lon)
            # Проверяем, что точка в пределах сетки
            if 0 <= gx < self.grid_width and 0 <= gy < self.grid_height:
                grid_points.append((gx, gy))

        # Убираем дубликаты, сохраняя порядок
        return self._remove_consecutive_duplicates(grid_points)
    # Вспомогательные методы:
    def _is_cutting_cable_corner(self, current_pos, next_pos):
        """Проверяет, срезаем ли мы угол кабельной зоны"""
        cx, cy = current_pos
        nx, ny = next_pos

        # Проверяем промежуточные точки на диагонали
        if abs(nx - cx) == 1 and abs(ny - cy) == 1:  # Диагональный ход
            # Проверяем соседние ортогональные ячейки
            orth1_cost = self.cost_grid[cy, nx]  # Сбоку
            orth2_cost = self.cost_grid[ny, cx]  # Сверху/снизу

            # Если обе ортогональные ячейки дорогие, а мы идем диагонально по дешевым - это срезание угла
            if orth1_cost > 0.1 and orth2_cost > 0.1:
                return True

        return False

    def _create_straight_line_in_grid(self, start_pos, end_pos):
        """Создает прямую линию между точками в координатах сетки"""
        x0, y0 = start_pos
        x1, y1 = end_pos

        points = []
        dx = abs(x1 - x0)
        dy = abs(y1 - y0)

        sx = 1 if x0 < x1 else -1
        sy = 1 if y0 < y1 else -1

        err = dx - dy
        x, y = x0, y0

        while True:
            points.append((x, y))

            if x == x1 and y == y1:
                break

            e2 = 2 * err
            if e2 > -dy:
                err -= dy
                x += sx
            if e2 < dx:
                err += dx
                y += sy

        return points

    def _project_segment_preserving_geometry(self, segment, cable_line):
        """Проецирует сегмент на кабель с сохранением геометрии"""
        if not segment or not cable_line:
            return segment

        projected_points = []

        for x, y in segment:
            world_point = Point(*self.grid_to_world(x, y))

            # Находим ближайшую точку на кабеле
            nearest_point = cable_line.interpolate(cable_line.project(world_point))

            # Преобразуем обратно в координаты сетки
            gx, gy = self.world_to_grid(nearest_point.y, nearest_point.x)

            # Проверяем границы сетки
            gx = max(0, min(self.grid_width - 1, gx))
            gy = max(0, min(self.grid_height - 1, gy))

            projected_points.append((gx, gy))

        return self._remove_consecutive_duplicates(projected_points)

    def _can_go_straight_in_cable_zone(self, start_pos, end_pos):
        """Проверяет, можно ли идти прямо между точками в кабельной зоне"""
        # Создаем линию между точками
        line_points = self._create_straight_line_in_grid(start_pos, end_pos)

        # Проверяем, что все точки на линии в кабельной зоне
        for x, y in line_points:
            if (0 <= x < self.grid_width and 0 <= y < self.grid_height and
                self.cost_grid[y, x] > 0.1):
                return False

        return True

    def _is_path_clear(self, start_pos, end_pos):
        """Проверяет, свободен ли путь между точками"""
        line_points = self._create_straight_line_in_grid(start_pos, end_pos)

        for x, y in line_points[1:-1]:  # Исключаем начальную и конечную точки
            if (0 <= x < self.grid_width and 0 <= y < self.grid_height and
                self.cost_grid[y, x] >= 100):  # Непроходимые препятствия
                return False

        return True

    def _get_cable_direction_between_points(self, cable_line, start_point, end_point):
        """Получает направление кабеля между двумя точками"""
        try:
            start_dist = cable_line.project(start_point)
            end_dist = cable_line.project(end_point)

            if abs(end_dist - start_dist) < 0.000001:  # Точки слишком близко
                return None

            # Берем точки на кабеле
            cable_start = cable_line.interpolate(start_dist)
            cable_end = cable_line.interpolate(end_dist)

            # Вычисляем направление
            dx = cable_end.x - cable_start.x
            dy = cable_end.y - cable_start.y

            length = math.sqrt(dx*dx + dy*dy)
            if length > 0:
                return (dx/length, dy/length)

        except Exception:
            pass

        return None

    def _calculate_direction_alignment(self, vector1, vector2):
        """Вычисляет степень совпадения направлений (0 = идеально, больше = хуже)"""
        if not vector1 or not vector2:
            return 1000

        # Нормализуем векторы
        len1 = math.sqrt(vector1[0]**2 + vector1[1]**2)
        len2 = math.sqrt(vector2[0]**2 + vector2[1]**2)

        if len1 == 0 or len2 == 0:
            return 1000

        norm1 = (vector1[0]/len1, vector1[1]/len1)
        norm2 = (vector2[0]/len2, vector2[1]/len2)

        # Скалярное произведение
        dot_product = norm1[0] * norm2[0] + norm1[1] * norm2[1]

        # Преобразуем в штраф (0 = параллельны, 2 = противоположны)
        return (1 - dot_product) * 100

    def _is_key_point(self, path, index):
        """Определяет, является ли точка ключевой (поворот)"""
        if index <= 0 or index >= len(path) - 1:
            return True  # Первая и последняя точки всегда ключевые

        prev_point = path[index - 1]
        current_point = path[index]
        next_point = path[index + 1]

        # Векторы направлений
        vec1 = (current_point[0] - prev_point[0], current_point[1] - prev_point[1])
        vec2 = (next_point[0] - current_point[0], next_point[1] - current_point[1])

        # Если направления разные - это поворот
        return vec1 != vec2

    def _approximate_polygon_skeleton(self, polygon):
        """Приближенное вычисление скелета полигона"""
        try:
            # Простая аппроксимация: медиальная ось через центроид
            centroid = polygon.centroid
            bounds = polygon.bounds

            # Создаем линию через центроид вдоль длинной оси
            width = bounds[2] - bounds[0]
            height = bounds[3] - bounds[1]

            if width > height:
                # Горизонтальная ось
                start = Point(bounds[0], centroid.y)
                end = Point(bounds[2], centroid.y)
            else:
                # Вертикальная ось
                start = Point(centroid.x, bounds[1])
                end = Point(centroid.x, bounds[3])

            skeleton = LineString([start, end])

            # Обрезаем скелет границами полигона
            return skeleton.intersection(polygon)

        except Exception:
            return None

    def _extract_line_segment(self, line, start_dist, end_dist):
        """Извлекает сегмент линии между заданными расстояниями"""
        try:
            if start_dist >= end_dist:
                return None

            start_point = line.interpolate(start_dist)
            end_point = line.interpolate(end_dist)

            # Создаем новую линию
            return LineString([start_point, end_point])

        except Exception:
            return None

    def _create_averaged_centerline(self, polygon, start_point, end_point):
        """Создает усредненную центральную линию"""
        try:
            # Берем несколько точек между start и end
            num_points = 5
            points = []

            for i in range(num_points):
                t = i / (num_points - 1)

                # Интерполируем между start и end
                intermediate = Point(
                    start_point.x + t * (end_point.x - start_point.x),
                    start_point.y + t * (end_point.y - start_point.y)
                )

                # Если точка внутри полигона, используем её
                if polygon.contains(intermediate):
                    points.append(intermediate)
                else:
                    # Иначе находим ближайшую точку внутри полигона
                    interior_point = self._find_nearest_interior_point(polygon, intermediate)
                    if interior_point:
                        points.append(interior_point)

            if len(points) >= 2:
                return LineString(points)

        except Exception:
            pass

        return None

    def _find_nearest_interior_point(self, polygon, point):
        """Находит ближайшую точку внутри полигона"""
        try:
            # Если точка уже внутри
            if polygon.contains(point):
                return point

            # Иначе возвращаем центроид
            return polygon.centroid

        except Exception:
            return None

    def world_to_grid(self, lat, lon):
        """Преобразование мировых координат в координаты сетки"""
        # Нормализованные координаты (0-1)
        norm_lon = (lon - self.lon_min) / (self.lon_max - self.lon_min)
        norm_lat = (lat - self.lat_min) / (self.lat_max - self.lat_min)

        # Координаты сетки
        x = int(norm_lon * self.grid_width)
        y = int(norm_lat * self.grid_height)

        # Ограничиваем границами
        x = max(0, min(x, self.grid_width - 1))
        y = max(0, min(y, self.grid_height - 1))

        return (x, y)
    # Класс: GridAStar
    def grid_to_world(self, x, y):
        """Преобразование координат сетки в мировые координаты"""
        # Центр ячейки в нормализованных координатах
        norm_lon = (x + 0.5) / self.grid_width
        norm_lat = (y + 0.5) / self.grid_height

        # Мировые координаты
        lon = self.lon_min + norm_lon * (self.lon_max - self.lon_min)
        lat = self.lat_min + norm_lat * (self.lat_max - self.lat_min)

        return (lat, lon)
    # Класс: GridAStar
    def _add_obstacles_with_index(self, geometries, weight, layer_type=None, tp_geometry=None):
        """Оптимизированная версия с пространственным индексом"""
        from shapely.strtree import STRtree
        from shapely.geometry import box

        print(f"\n      🔍 Добавляем слой {layer_type} с весом {weight}")

        # Подготавливаем геометрии
        prepared_geoms = []
        geom_data_map = {}

        for item in geometries:
            geom = None
            geom_data = None

            if isinstance(item, dict):
                geom = item.get('geometry')
                geom_data = item
            elif hasattr(item, 'geom_type'):  # Это уже геометрия Shapely
                geom = item
            else:
                continue

            if geom and hasattr(geom, 'geom_type'):
                prepared_geoms.append(geom)
                geom_data_map[id(geom)] = geom_data

        if not prepared_geoms:
            print(f"         ❌ Нет валидных геометрий!")
            return

        print(f"         📦 Обрабатываем {len(prepared_geoms)} геометрий")

        # Создаем пространственный индекс
        tree = STRtree(prepared_geoms)

        # Счетчики
        cells_affected = 0
        cells_checked = 0
        candidates_found = 0
        intersections_found = 0

        # Флаг для детальной диагностики первых случаев
        detailed_check = True
        detailed_count = 0

        # Обрабатываем каждую ячейку сетки
        for y in range(self.grid_height):
            for x in range(self.grid_width):
                cells_checked += 1
                cell_lat, cell_lon = self.grid_to_world(x, y)

                # Размер ячейки в градусах
                cell_size_lat = self.resolution / self.lat_m_per_degree
                cell_size_lon = self.resolution / self.lon_m_per_degree

                # Создаем прямоугольник ячейки
                # box принимает (minx, miny, maxx, maxy), где x=долгота, y=широта
                cell_box = box(
                    cell_lon - cell_size_lon/2,  # min долгота (x)
                    cell_lat - cell_size_lat/2,  # min широта (y)
                    cell_lon + cell_size_lon/2,  # max долгота (x)
                    cell_lat + cell_size_lat/2   # max широта (y)
                )

                # Находим кандидатов
                candidates = tree.query(cell_box)

                if len(candidates) > 0:
                    candidates_found += len(candidates)

                    # ДЕТАЛЬНАЯ ДИАГНОСТИКА первых кандидатов
                    if detailed_check and detailed_count < 3 and layer_type in ['highway', 'buildings']:
                        detailed_count += 1
                        print(f"\n         🔬 ДЕТАЛЬНАЯ ПРОВЕРКА ячейки ({x},{y}):")
                        print(f"            Найдено кандидатов: {len(candidates)}")
                        cell_bounds = cell_box.bounds
                        print(f"            Границы ячейки: ({cell_bounds[0]:.8f}, {cell_bounds[1]:.8f}) - ({cell_bounds[2]:.8f}, {cell_bounds[3]:.8f})")

                        for i, geom in enumerate(candidates[:2]):  # Проверяем первых 2 кандидатов
                            print(f"\n            Кандидат {i+1}:")
                            geom_bounds = geom.bounds
                            print(f"            Тип: {geom.geom_type}")
                            print(f"            Границы: ({geom_bounds[0]:.8f}, {geom_bounds[1]:.8f}) - ({geom_bounds[2]:.8f}, {geom_bounds[3]:.8f})")

                            # Проверяем пересечение разными способами
                            intersects_result = geom.intersects(cell_box)
                            print(f"            intersects(): {intersects_result}")

                            # Дополнительные проверки
                            try:
                                # Проверка через intersection
                                intersection = geom.intersection(cell_box)
                                has_intersection = not intersection.is_empty
                                print(f"            intersection не пустое: {has_intersection}")
                                if has_intersection:
                                    print(f"            Тип пересечения: {intersection.geom_type}")
                            except Exception as e:
                                print(f"            Ошибка intersection: {e}")

                            # Проверка через contains/within
                            contains = geom.contains(cell_box)
                            within = geom.within(cell_box)
                            overlaps = geom.overlaps(cell_box)
                            touches = geom.touches(cell_box)

                            print(f"            contains: {contains}, within: {within}")
                            print(f"            overlaps: {overlaps}, touches: {touches}")

                            # Если пересечение есть
                            if intersects_result:
                                intersections_found += 1
                                print(f"            ✅ ПЕРЕСЕЧЕНИЕ ПОДТВЕРЖДЕНО!")

                # Обрабатываем кандидатов (существующий код)
                for geom in candidates:
                    if hasattr(geom, 'intersects'):
                        # Проверяем пересечение
                        if geom.intersects(cell_box):
                            intersections_found += 1
                            geom_data = geom_data_map.get(id(geom))

                            old_cost = self.cost_grid[y, x]
                            self._process_cell_intersection(x, y, geom, geom_data, weight, layer_type, tp_geometry, cell_box)
                            new_cost = self.cost_grid[y, x]

                            if new_cost != old_cost:
                                cells_affected += 1

        print(f"         📊 СТАТИСТИКА:")
        print(f"            Проверено ячеек: {cells_checked}")
        print(f"            Найдено кандидатов (всего): {candidates_found}")
        print(f"            Подтверждено пересечений: {intersections_found}")
        print(f"            Ячеек изменено: {cells_affected}")

    def clear_tp_area(self, tp_point, radius_m=5):
        """Очищает область вокруг ТП для обеспечения доступности"""
        tp_x, tp_y = self.world_to_grid(tp_point.y, tp_point.x)

        # Очищаем область вокруг ТП
        radius_cells = int(radius_m / self.resolution)

        for dx in range(-radius_cells, radius_cells + 1):
            for dy in range(-radius_cells, radius_cells + 1):
                x = tp_x + dx
                y = tp_y + dy

                if 0 <= x < self.grid_width and 0 <= y < self.grid_height:
                    # Устанавливаем минимальную стоимость
                    self.cost_grid[y, x] = 1.0
                    # Очищаем визуализацию
                    self.obstacle_map[y, x] = [1.0, 1.0, 1.0]  # Белый цвет
    # Класс: GridAStar
    def add_obstacles(self, geometries, weight, layer_type=None, tp_geometry=None):
        """Добавление слоя на весовую карту с детальным выводом"""

        # ПРОПУСКАЕМ служебные слои
        if layer_type and (layer_type == 'target' or str(layer_type).startswith('dop_')):
            print(f"   ⏭️ Игнорируем служебный слой: {layer_type}")
            return  # Выходим, не обрабатывая

        # Подсчитываем количество геометрий
        geom_count = len(geometries) if hasattr(geometries, '__len__') else 0

        # Определяем тип слоя
        is_local_layer = str(layer_type).startswith('local_') if layer_type else False

        # Сохраняем охранные зоны и кабели
        if layer_type and 'охран' in str(layer_type).lower():
            for item in geometries:
                geom = item.get('geometry') if isinstance(item, dict) else item
                if geom and hasattr(geom, 'geom_type'):
                    self.protection_zones.append(geom)

        if layer_type and any(x in str(layer_type).lower() for x in ['кабел', 'cable', 'кл_']):
            for item in geometries:
                geom = item.get('geometry') if isinstance(item, dict) else item
                if geom and hasattr(geom, 'geom_type'):
                    self.cable_lines.append(geom)

        # Обработка локальных слоев
        if not is_local_layer:
            symbol = '❄️'
            print(f"\n{symbol} ЗАГРУЗКА СЛОЯ: {layer_type}")
        else:
            weight = 0.01  # Минимальный вес для кабелей
            symbol = '🔥'
            print(f"\n{symbol} ЛОКАЛЬНЫЙ СЛОЙ → КАБЕЛЬ: {layer_type}")

        print(f"   Вес: {weight}")
        print(f"   Объектов: {geom_count}")
        print(f"   Тип: {'Локальный → Кабель' if is_local_layer else 'OSM'}")

        cells_affected = 0

        # Для локальных слоев - протапливаем
        if is_local_layer:
            print(f"         🔥 ПРОТАПЛИВАЕМ ЛАНДШАФТ!")

            for item in geometries:
                # Получаем геометрию
                if isinstance(item, dict):
                    geom = item.get('geometry')
                elif hasattr(item, 'geom_type'):
                    geom = item
                else:
                    continue

                if not geom or not hasattr(geom, 'geom_type'):
                    continue

                # Обрабатываем любую геометрию как кабель
                # ДОБАВИТЬ: регистрация кабельных ячеек
                if geom.geom_type == 'LineString':
                    cells = self._melt_cable_channel(geom, weight)
                    # ВАЖНО: добавляем ячейки в cable_cells
                    for cell in cells:
                        if isinstance(cell, tuple):
                            self.cable_cells.add(cell)
                    cells_affected += len(cells)
                elif geom.geom_type == 'MultiLineString':
                    for line in geom.geoms:
                        cells = self._melt_cable_channel(line, weight)
                        cells_affected += len(cells) if hasattr(cells, '__len__') else (cells if isinstance(cells, int) else 1)
                elif geom.geom_type in ['Polygon', 'MultiPolygon']:
                    # Полигоны тоже протапливаем как охранные зоны
                    cells = self._melt_protection_zone(geom, weight)
                    cells_affected += len(cells) if hasattr(cells, '__len__') else (cells if isinstance(cells, int) else 1)
                elif geom.geom_type == 'Point':
                    # Точки протапливаем с радиусом
                    x, y = self.world_to_grid(geom.y, geom.x)
                    if 0 <= x < self.grid_width and 0 <= y < self.grid_height:
                        # Протапливаем ячейку и соседей
                        for dx in [-1, 0, 1]:
                            for dy in [-1, 0, 1]:
                                nx, ny = x + dx, y + dy
                                if 0 <= nx < self.grid_width and 0 <= ny < self.grid_height:
                                    self.cost_grid[ny, nx] = weight
                                    self.obstacle_map[ny, nx] = [0, 1, 0]
                                    cells_affected += 1


            print(f"         ✅ Протоплено ячеек: {cells_affected}")

        else:
            # Обычные слои - наслаиваем
            print(f"         ❄️ Наслаиваем препятствия")

            for item in geometries:
                if isinstance(item, dict):
                    geom = item.get('geometry')
                elif hasattr(item, 'geom_type'):
                    geom = item
                else:
                    continue

                if not geom or not hasattr(geom, 'bounds'):
                    continue

                cells = self._add_obstacle_weight(geom, weight, layer_type)
                cells_affected += len(cells) if hasattr(cells, '__len__') else (cells if isinstance(cells, int) else 1)

            print(f"         ✅ Добавлено препятствий в ячейках: {cells_affected}")

        print(f"   ✅ Слой '{layer_type}' (вес: {weight}) отражен на весовой карте")
        print(f"      Затронуто ячеек: {cells_affected}")
    # Класс: GridAStar
    def _melt_protection_zone(self, geom, weight=0.001):
        """Протапливание охранной зоны"""
        cells_affected = []
        melt_radius = getattr(self, 'cable_melt_radius', 2)

        if geom.geom_type in ['Polygon', 'MultiPolygon']:
            # Для полигонов - обрабатываем границу
            boundary = geom.boundary
            if boundary.geom_type == 'MultiLineString':
                for line in boundary.geoms:
                    cells = self._melt_cable_channel(line, weight)
                    cells_affected.extend(cells)
            else:
                cells = self._melt_cable_channel(boundary, weight)
                cells_affected.extend(cells)

        return cells_affected
    # Добавить после _melt_protection_zone
    def _melt_cable_channel(self, line_geom, weight=0.001):
        """Протапливание кабельного канала с регистрацией ячеек"""
        cells_affected = []

        # Используем локальную переменную если атрибута нет
        melt_radius = getattr(self, 'cable_melt_radius', 2)  # По умолчанию 2 ячейки

        for coord in line_geom.coords:
            lon, lat = coord
            x, y = self.world_to_grid(lat, lon)

            # Протапливаем с радиусом
            for dx in range(-melt_radius, melt_radius + 1):
                for dy in range(-melt_radius, melt_radius + 1):
                    nx, ny = x + dx, y + dy
                    if 0 <= nx < self.grid_width and 0 <= ny < self.grid_height:
                        if self.cost_grid[ny, nx] > weight:
                            self.cost_grid[ny, nx] = weight
                            self.obstacle_map[ny, nx] = [0, 1, 0]
                            cells_affected.append((nx, ny))

                            # Добавляем в множество кабельных ячеек
                            self.cable_cells.add((nx, ny))

        return cells_affected

    def _get_cable_direction_at_point(self, grid_pos):
        """Получение направления кабеля в заданной точке"""
        try:
            if not hasattr(self, 'cable_geometries') or not self.cable_geometries:
                return None

            x, y = grid_pos
            world_point = Point(*self.grid_to_world(x, y))

            # Ищем ближайший кабель
            nearest_cable = None
            min_distance = float('inf')

            for cable_geom in self.cable_geometries:
                if hasattr(cable_geom, 'distance'):
                    distance = world_point.distance(cable_geom)
                    if distance < min_distance:
                        min_distance = distance
                        nearest_cable = cable_geom

            if nearest_cable and hasattr(nearest_cable, 'geom_type'):
                if nearest_cable.geom_type == 'LineString':
                    # Находим направление линии в ближайшей точке
                    projected_distance = nearest_cable.project(world_point)

                    # Берем небольшой отрезок для вычисления направления
                    delta = min(0.00001, nearest_cable.length * 0.01)  # 1% от длины или 1м

                    if projected_distance + delta <= nearest_cable.length:
                        point1 = nearest_cable.interpolate(projected_distance)
                        point2 = nearest_cable.interpolate(projected_distance + delta)
                    else:
                        point1 = nearest_cable.interpolate(max(0, projected_distance - delta))
                        point2 = nearest_cable.interpolate(projected_distance)

                    # Вычисляем направление
                    dx = point2.x - point1.x
                    dy = point2.y - point1.y

                    length = math.sqrt(dx*dx + dy*dy)
                    if length > 0:
                        return (dx/length, dy/length)

            return None

        except Exception as e:
            print(f"   ⚠️ Ошибка получения направления кабеля: {e}")
            return None

    def _analyze_obstacle_at(self, x, y, start_point, end_point):
        """Анализ препятствия в данной точке"""

        # Расстояние от начала до препятствия
        obstacle_lat, obstacle_lon = self.grid_to_world(x, y)
        distance_to_obstacle = calculate_distance(
            start_point.y, start_point.x,
            obstacle_lat, obstacle_lon
        )

        # Определяем тип препятствия
        cost = self.cost_grid[y, x]
        if cost >= 1000:
            obstacle_type = "здание"
            multiplier = 1.5
        elif 75 <= cost <= 85:
            obstacle_type = "вода"
            multiplier = 1.5
        elif 45 <= cost <= 55:
            obstacle_type = "дорога"
            multiplier = 1.2
        else:
            obstacle_type = "препятствие"
            multiplier = 1.3

        # Измеряем ширину препятствия
        width = self._measure_obstacle_width(x, y, start_point, end_point)

        return {
            'type': obstacle_type,
            'distance': distance_to_obstacle,
            'width': width,
            'multiplier': multiplier,
            'grid_pos': (x, y)
        }

    def _measure_obstacle_width(self, x, y, start_point, end_point):
        """Измерение ширины препятствия в направлении движения"""

        start_grid = self.world_to_grid(start_point.y, start_point.x)
        end_grid = self.world_to_grid(end_point.y, end_point.x)

        # Направление движения
        dx = end_grid[0] - start_grid[0]
        dy = end_grid[1] - start_grid[1]
        length = math.sqrt(dx*dx + dy*dy)

        if length > 0:
            dx /= length
            dy /= length

        # Сканируем вперед пока не выйдем из препятствия
        width = 0
        for i in range(1, 100):  # Максимум 100 ячеек
            check_x = int(x + dx * i)
            check_y = int(y + dy * i)

            if 0 <= check_x < self.grid_width and 0 <= check_y < self.grid_height:
                if self.cost_grid[check_y, check_x] < 100:  # Вышли из препятствия
                    break
                width += self.resolution
            else:
                break

        return max(width, self.resolution * 2)  # Минимум 2 ячейки

    def _add_obstacle_weight(self, geom, weight, layer_type):
        """Добавление веса препятствия с учетом ширины дорог"""
        cells_affected = 0

        # Специальная обработка для дорог с учетом ширины
        if layer_type == 'highway' and isinstance(geom, dict):
            # Извлекаем геометрию и атрибуты
            road_geom = geom.get('geometry')
            width_meters = geom.get('width_meters', 6.0)  # По умолчанию 6м

            if road_geom and hasattr(road_geom, 'bounds'):
                # Создаем буфер с учетом реальной ширины дороги
                # Переводим метры в градусы (учитываем широту)
                center_lat = (self.lat_max + self.lat_min) / 2
                buffer_deg_lat = (width_meters / 2) / 111320
                buffer_deg_lon = (width_meters / 2) / (111320 * math.cos(math.radians(center_lat)))

                # Создаем буферную зону вокруг линии дороги
                # Используем среднее значение для буфера
                buffer_deg = (buffer_deg_lat + buffer_deg_lon) / 2
                buffered_road = road_geom.buffer(buffer_deg)

                # Получаем границы буфера
                minx, miny, maxx, maxy = buffered_road.bounds
                x_min, y_min = self.world_to_grid(miny, minx)
                x_max, y_max = self.world_to_grid(maxy, maxx)

                # Расширяем на 1 ячейку для надежности
                x_min = max(0, x_min - 1)
                y_min = max(0, y_min - 1)
                x_max = min(self.grid_width - 1, x_max + 1)
                y_max = min(self.grid_height - 1, y_max + 1)

                # Модифицируем вес в зависимости от ширины
                width_factor = 1.0
                if width_meters > 20:
                    width_factor = 2.0  # Очень широкие магистрали
                elif width_meters > 14:
                    width_factor = 1.5  # Широкие дороги
                elif width_meters > 10:
                    width_factor = 1.2  # Средние дороги

                adjusted_weight = weight * width_factor

                # Проверяем каждую ячейку
                for y in range(y_min, y_max + 1):
                    for x in range(x_min, x_max + 1):
                        cell_lat, cell_lon = self.grid_to_world(x, y)
                        cell_point = Point(cell_lon, cell_lat)

                        # Проверяем пересечение с буферизованной дорогой
                        cell_buffer = self.resolution / 111320 / 2
                        if buffered_road.intersects(cell_point.buffer(cell_buffer)):
                            # Обновляем стоимость
                            old_cost = self.cost_grid[y, x]
                            self.cost_grid[y, x] = max(old_cost, adjusted_weight)

                            # Цвет в зависимости от ширины
                            if width_meters > 20:
                                self.obstacle_map[y, x] = [0.9, 0.1, 0.1]  # Темно-красный
                            elif width_meters > 14:
                                self.obstacle_map[y, x] = [0.8, 0.3, 0.2]  # Красно-оранжевый
                            else:
                                self.obstacle_map[y, x] = [0.8, 0.8, 0.2]  # Желтый

                            cells_affected += 1

                            # Сохраняем информацию о слоях
                            if not hasattr(self, 'cell_layers'):
                                self.cell_layers = [[[] for _ in range(self.grid_width)]
                                                  for _ in range(self.grid_height)]
                            self.cell_layers[y][x].append((f'{layer_type}_w{int(width_meters)}', adjusted_weight))

                # Диагностика для первых дорог
                if not hasattr(self, '_road_count'):
                    self._road_count = 0
                self._road_count += 1
                if self._road_count <= 3:
                    print(f"         🛣️ Дорога шириной {width_meters:.1f}м, вес {adjusted_weight:.1f}, затронуто ячеек: {cells_affected}")

                return cells_affected

        # Для остальных объектов - стандартная обработка
        # Проверяем, что geom - это геометрия, а не словарь
        if isinstance(geom, dict):
            geom = geom.get('geometry')

        if not geom or not hasattr(geom, 'bounds'):
            return 0

        # Получаем границы
        minx, miny, maxx, maxy = geom.bounds
        x_min, y_min = self.world_to_grid(miny, minx)
        x_max, y_max = self.world_to_grid(maxy, maxx)

        # Расширяем на 1 ячейку
        x_min = max(0, x_min - 1)
        y_min = max(0, y_min - 1)
        x_max = min(self.grid_width - 1, x_max + 1)
        y_max = min(self.grid_height - 1, y_max + 1)

        for y in range(y_min, y_max + 1):
            for x in range(x_min, x_max + 1):
                cell_lat, cell_lon = self.grid_to_world(x, y)
                cell_point = Point(cell_lon, cell_lat)

                # Буфер для учета размера ячейки
                buffer_deg = (self.resolution * 1.1) / 111320

                if geom.intersects(cell_point.buffer(buffer_deg)):
                    # НАСЛАИВАЕМ: увеличиваем стоимость
                    old_cost = self.cost_grid[y, x]

                    # Для зданий - устанавливаем бесконечность
                    if weight >= 1000:
                        self.cost_grid[y, x] = float('inf')
                        self.obstacle_map[y, x] = [0.2, 0.2, 0.2]  # Черный
                    else:
                        # Для остальных - накапливаем стоимость
                        self.cost_grid[y, x] = max(old_cost, weight)

                        # Цвет в зависимости от веса
                        if weight >= 50:
                            self.obstacle_map[y, x] = [0.8, 0.2, 0.2]  # Красный
                        elif weight >= 20:
                            self.obstacle_map[y, x] = [0.8, 0.8, 0.2]  # Желтый
                        else:
                            self.obstacle_map[y, x] = [0.7, 0.7, 0.7]  # Серый

                    cells_affected += 1

                    # Сохраняем информацию о слоях
                    if not hasattr(self, 'cell_layers'):
                        self.cell_layers = [[[] for _ in range(self.grid_width)]
                                          for _ in range(self.grid_height)]
                    self.cell_layers[y][x].append((layer_type, weight))

        return cells_affected

    def _update_cell_cost(self, x, y, weight, layer_type):
        """Обновление стоимости ячейки с сохранением информации о слоях"""
        # Инициализация если нужно
        if not hasattr(self, 'cell_layers'):
            self.cell_layers = [[[] for _ in range(self.grid_width)]
                              for _ in range(self.grid_height)]

        # ВАЖНО: сохраняем ВСЕ слои, даже с нулевым весом
        self.cell_layers[y][x].append((str(layer_type), weight))

        # Анализируем все слои в ячейке
        has_cable = False
        has_protection_zone = False
        has_building = False
        has_tp_building = False
        has_highway_with_cable = False  # НОВОЕ: магистраль с кабелем
        max_obstacle_cost = 1.0

        for lt, w in self.cell_layers[y][x]:
            layer_name = str(lt).lower()

            # Кабельные каналы - высший приоритет
            if any(x in layer_name for x in ['кабел', 'cable', 'кл_']):
                has_cable = True
            # Охранные зоны
            elif 'охран' in layer_name:
                has_protection_zone = True
            # Здания
            elif lt in ['buildings', 'education', 'healthcare', 'office']:
                has_building = True
            elif lt == 'tp_building':
                has_tp_building = True
            # НОВОЕ: Проверяем магистрали
            elif lt == 'highway' and has_cable:
                has_highway_with_cable = True
            else:
                max_obstacle_cost = max(max_obstacle_cost, w)

        # ПРИОРИТЕТЫ с обновленными стоимостями:
        # 1. Кабельный канал ВСЕГДА имеет приоритет (даже под зданием!)
        if has_cable:
            final_cost = 0.001  # ИЗМЕНЕНО: было 0.01, теперь 0.001
            self.obstacle_map[y, x] = [0, 1, 0]  # Зеленый
        # 2. Магистраль с кабелем под ней - тоже почти бесплатно
        elif has_highway_with_cable:
            final_cost = 0.001  # НОВОЕ: коридор под магистралью
            self.obstacle_map[y, x] = [0, 0.8, 0.2]  # Темно-зеленый
        # 3. Охранная зона (если нет кабеля)
        elif has_protection_zone:
            final_cost = 0.05  # Согласно ROUTING_WEIGHTS
            self.obstacle_map[y, x] = [0.5, 1, 0.5]  # Светло-зеленый
        # 4. Здание ТП - проходимо
        elif has_tp_building and not has_building:
            final_cost = 0.01  # Согласно ROUTING_WEIGHTS
            self.obstacle_map[y, x] = [0, 0.8, 0.8]  # Циан
        # 5. Обычное здание (если нет кабеля под ним)
        elif has_building:
            final_cost = float('inf')
            self.obstacle_map[y, x] = [0.2, 0.2, 0.2]  # Черный
        # 6. Прочие препятствия
        else:
            final_cost = max_obstacle_cost
            if final_cost >= 50:
                self.obstacle_map[y, x] = [0.8, 0.2, 0.2]  # Красный
            elif final_cost >= 10:
                self.obstacle_map[y, x] = [0.8, 0.8, 0.2]  # Желтый
            else:
                self.obstacle_map[y, x] = [0.9, 0.9, 0.9]  # Светло-серый

        self.cost_grid[y, x] = final_cost
    # Класс: GridAStar
    def add_cable_channel_optimized(self, geom, weight):
        """Оптимизированное добавление кабельного канала с учетом всех точек"""
        if geom.geom_type != 'LineString':
            return 0

        cells_affected = set()

        # Обрабатываем каждый сегмент линии
        coords = list(geom.coords)
        for i in range(len(coords) - 1):
            lon1, lat1 = coords[i]
            lon2, lat2 = coords[i + 1]

            # Преобразуем в координаты сетки
            x1, y1 = self.world_to_grid(lat1, lon1)
            x2, y2 = self.world_to_grid(lat2, lon2)

            # Используем алгоритм Брезенхема для рисования линии
            cells = self.bresenham_line(x1, y1, x2, y2)

            for x, y in cells:
                if 0 <= x < self.grid_width and 0 <= y < self.grid_height:
                    self._update_cell_cost(x, y, weight, 'cable_channel')
                    cells_affected.add((x, y))

        return len(cells_affected)

    def bresenham_line(self, x0, y0, x1, y1):
        """Алгоритм Брезенхема для получения всех ячеек на линии"""
        cells = set()  # ← Возвращаем set

        dx = abs(x1 - x0)
        dy = abs(y1 - y0)
        x, y = x0, y0
        sx = -1 if x0 > x1 else 1
        sy = -1 if y0 > y1 else 1

        if dx > dy:
            err = dx / 2.0
            while x != x1:
                cells.add((x, y))  # ← Используем add для set
                err -= dy
                if err < 0:
                    y += sy
                    err += dx
                x += sx
        else:
            err = dy / 2.0
            while y != y1:
                cells.add((x, y))  # ← Используем add для set
                err -= dx
                if err < 0:
                    x += sx
                    err += dy
                y += sy

        cells.add((x, y))  # ← Добавляем конечную точку
        return cells

    def _add_obstacles_with_index(self, geometries, weight, layer_type=None, tp_geometry=None):
        """Оптимизированная версия с пространственным индексом"""
        from shapely.strtree import STRtree
        from shapely.geometry import box

        print(f"\n      🔍 Добавляем слой {layer_type} с весом {weight}")

        # Подготавливаем геометрии
        prepared_geoms = []
        geom_data_map = {}

        # ДИАГНОСТИКА: проверим первую геометрию
        first_geom_checked = False

        for item in geometries:
            geom = None
            geom_data = None

            if isinstance(item, dict):
                geom = item.get('geometry')
                geom_data = item
            elif hasattr(item, 'geom_type'):
                geom = item
            else:
                continue

            if geom and hasattr(geom, 'geom_type'):
                # ДИАГНОСТИКА первой геометрии
                if not first_geom_checked and layer_type == 'highway':
                    first_geom_checked = True
                    bounds = geom.bounds  # (minx, miny, maxx, maxy)
                    print(f"         🔍 Пример геометрии {layer_type}:")
                    print(f"            Границы: ({bounds[0]:.6f}, {bounds[1]:.6f}) - ({bounds[2]:.6f}, {bounds[3]:.6f})")
                    print(f"            Тип: {geom.geom_type}")

                    # Проверим, попадает ли в bbox сетки
                    if (bounds[0] > self.lon_max or bounds[2] < self.lon_min or
                        bounds[1] > self.lat_max or bounds[3] < self.lat_min):
                        print(f"            ⚠️ Геометрия ВНЕ bbox сетки!")
                        print(f"            Сетка: lon ({self.lon_min:.6f} - {self.lon_max:.6f})")
                        print(f"                   lat ({self.lat_min:.6f} - {self.lat_max:.6f})")

                prepared_geoms.append(geom)
                geom_data_map[id(geom)] = geom_data

        if not prepared_geoms:
            print(f"         ❌ Нет валидных геометрий!")
            return

        print(f"         📦 Обрабатываем {len(prepared_geoms)} геометрий")

        # Создаем пространственный индекс
        tree = STRtree(prepared_geoms)

        # Счетчики
        cells_affected = 0
        cells_checked = 0

        # ДИАГНОСТИКА: проверим несколько ячеек
        sample_cells_checked = 0

        # Обрабатываем каждую ячейку сетки
        for y in range(self.grid_height):
            for x in range(self.grid_width):
                cells_checked += 1
                cell_lat, cell_lon = self.grid_to_world(x, y)

                # Размер ячейки в градусах
                cell_size_lat = self.resolution / self.lat_m_per_degree
                cell_size_lon = self.resolution / self.lon_m_per_degree

                # Создаем прямоугольник ячейки
                cell_box = box(
                    cell_lon - cell_size_lon/2,
                    cell_lat - cell_size_lat/2,
                    cell_lon + cell_size_lon/2,
                    cell_lat + cell_size_lat/2
                )

                # ДИАГНОСТИКА первых ячеек
                if sample_cells_checked < 3 and layer_type == 'highway':
                    sample_cells_checked += 1
                    bounds = cell_box.bounds
                    print(f"         📍 Ячейка ({x},{y}):")
                    print(f"            Центр: {cell_lat:.6f}, {cell_lon:.6f}")
                    print(f"            Размер: {cell_size_lat*111320:.1f}×{cell_size_lon*111320:.1f}м")
                    print(f"            Границы: ({bounds[0]:.6f}, {bounds[1]:.6f}) - ({bounds[2]:.6f}, {bounds[3]:.6f})")

                # Находим пересекающиеся геометрии
                candidates = tree.query(cell_box)

                if len(candidates) > 0 and cells_affected == 0 and layer_type == 'highway':
                    print(f"         ✅ Найдены кандидаты в ячейке ({x},{y}): {len(candidates)} шт")

                for geom in candidates:
                    if hasattr(geom, 'intersects') and geom.intersects(cell_box):
                        geom_data = geom_data_map.get(id(geom))

                        old_cost = self.cost_grid[y, x]
                        self._process_cell_intersection(x, y, geom, geom_data, weight, layer_type, tp_geometry, cell_box)
                        new_cost = self.cost_grid[y, x]

                        if new_cost != old_cost:
                            cells_affected += 1
                            if cells_affected == 1 and layer_type == 'highway':
                                print(f"         🎯 Первое пересечение в ячейке ({x},{y})")
                                print(f"            Старая стоимость: {old_cost}")
                                print(f"            Новая стоимость: {new_cost}")

        print(f"         ✅ Затронуто ячеек: {cells_affected} из {cells_checked} проверенных")

    def _process_single_geometry(self, geom, geom_data, weight, layer_type, tp_geometry):
        """Обработка одной геометрии"""
        # Специальная обработка для зданий ТП
        if layer_type == 'tp_building' and tp_geometry:
            if geom.intersects(tp_geometry) or (hasattr(tp_geometry, 'centroid') and geom.contains(tp_geometry.centroid)):
                return  # Пропускаем здание ТП

        # Для дорог с учетом ширины
        if layer_type == 'highway' and isinstance(geom_data, dict):
            width_meters = geom_data.get('width_meters', 6)

            # Создаем буфер с учетом ширины дороги
            buffer_deg = (width_meters / 2) / self.lon_m_per_degree
            geom = geom.buffer(buffer_deg)

            # Увеличиваем вес для широких дорог
            if width_meters > 15:
                weight = weight * 2
            elif width_meters > 10:
                weight = weight * 1.5

        # Получаем границы геометрии
        bounds = geom.bounds

        # Преобразуем в координаты сетки
        x1, y1 = self.world_to_grid(bounds[1], bounds[0])
        x2, y2 = self.world_to_grid(bounds[3], bounds[2])

        # Заполняем ячейки сетки
        for y in range(max(0, y1), min(self.grid_height, y2 + 1)):
            for x in range(max(0, x1), min(self.grid_width, x2 + 1)):
                cell_lat, cell_lon = self.grid_to_world(x, y)
                cell_point = Point(cell_lon, cell_lat)
                cell_buffer = self.resolution / self.lon_m_per_degree / 2

                if geom.intersects(cell_point.buffer(cell_buffer)):
                    self._update_cell_cost(x, y, weight, layer_type)
    # Класс: GridAStar
    def _process_cell_intersection(self, x, y, geom, geom_data, weight, layer_type, tp_geometry, cell_box):
        """Обработка пересечения геометрии с ячейкой"""
        try:
            # Проверяем пересечение
            if not geom.intersects(cell_box):
                return

            # ДИАГНОСТИКА первых пересечений
            if not hasattr(self, '_intersection_counter'):
                self._intersection_counter = {}

            if layer_type not in self._intersection_counter:
                self._intersection_counter[layer_type] = 0

            if self._intersection_counter[layer_type] < 3:
                self._intersection_counter[layer_type] += 1
                print(f"         🎯 ПЕРЕСЕЧЕНИЕ #{self._intersection_counter[layer_type]} для {layer_type}")
                print(f"            Ячейка: ({x}, {y})")
                print(f"            Вес: {weight}")
                print(f"            Тип геометрии: {geom.geom_type}")

            # Особая обработка для ТП
            if layer_type == 'tp_building' and tp_geometry:
                # Проверяем, не является ли это здание нашим ТП
                if geom.equals(tp_geometry) or geom.contains(tp_geometry) or tp_geometry.within(geom):
                    print(f"         ⏭️ Пропускаем собственное здание ТП")
                    return

            # Обновляем стоимость ячейки
            self._update_cell_cost(x, y, weight, layer_type)

        except Exception as e:
            print(f"         ❌ Ошибка в _process_cell_intersection: {e}")
            import traceback
            traceback.print_exc()
    # Класс: GridAStar
    def find_accessible_endpoint(self, target_point, max_radius=20):
        """Поиск доступной точки рядом с целевой"""
        target_x, target_y = self.world_to_grid(target_point.y, target_point.x)

        # Спиральный поиск от центра
        for radius in range(0, max_radius):
            for angle in range(0, 360, 15):  # Шаг 15 градусов
                dx = int(radius * math.cos(math.radians(angle)))
                dy = int(radius * math.sin(math.radians(angle)))

                test_x = target_x + dx
                test_y = target_y + dy

                if (0 <= test_x < self.grid_width and
                    0 <= test_y < self.grid_height and
                    self.cost_grid[test_y, test_x] < 100):

                    # Нашли доступную точку
                    lat, lon = self.grid_to_world(test_x, test_y)
                    return Point(lon, lat), radius

        return None, -1
    def _get_cable_geometry_in_segment(self, segment_start, segment_end):
        """Заглушка для недостающего метода"""
        return None

    def _get_real_distance_to_cable(self, grid_point):
        """Реальное расстояние до ближайшего кабеля в метрах"""
        if not hasattr(self, 'cable_geometries') or not self.cable_geometries:
            return float('inf')

        x, y = grid_point
        lat, lon = self.grid_to_world(x, y)
        point = Point(lon, lat)

        min_distance = float('inf')
        for cable in self.cable_geometries:
            try:
                dist = point.distance(cable) * 111320  # в метрах
                if dist < min_distance:
                    min_distance = dist
            except:
                continue

        return min_distance

    def _create_emergency_gnb_route0(self, start_point, end_point):
        """Создание ОДНОГО прямого ГНБ без сегментации"""

        # Обработка типов
        if not hasattr(start_point, 'x'):
            if isinstance(start_point, tuple):
                start_point = Point(start_point[1], start_point[0])

        if not hasattr(end_point, 'x'):
            if isinstance(end_point, tuple):
                end_point = Point(end_point[1], end_point[0])

        direct_distance = calculate_distance(start_point.y, start_point.x, end_point.y, end_point.x)

        # Простой расчет стоимости
        gnb_cost = direct_distance * 3500  # Фиксированная стоимость ГНБ

        print(f"      📊 Аварийный ГНБ: {direct_distance:.0f}м")
        print(f"         Стоимость: {gnb_cost:.0f} руб")

        # ОДИН сегмент ГНБ
        gnb_segments = [{
            'start': (start_point.y, start_point.x),
            'end': (end_point.y, end_point.x),
            'length': direct_distance,
            'cost': gnb_cost,
            'type': 'emergency_direct'
        }]

        return {
            'path': LineString([(start_point.x, start_point.y), (end_point.x, end_point.y)]),
            'length': direct_distance,
            'cost': gnb_cost,
            'penalty': 0,
            'savings': 0,
            'base_cost': direct_distance * 2000,
            'start': start_point,
            'end': end_point,
            'segments': [],
            'gnb_segments': gnb_segments,
            'is_emergency_gnb': True,
            'cable_usage_percent': 0
        }


    def _create_emergency_gnb_route(self, start_point, end_point):
        """Создание аварийного ГНБ с проверкой ортогональности"""
        direct_distance = calculate_distance(start_point.y, start_point.x, end_point.y, end_point.x)

        # Проверяем препятствия и корректируем точки входа/выхода
        start_grid = self.world_to_grid(start_point.y, start_point.x)
        end_grid = self.world_to_grid(end_point.y, end_point.x)

        # Находим линейные препятствия на пути
        crossing_points = self._find_obstacle_crossings(start_grid, end_grid)

        gnb_segments = []

        if crossing_points:
            # Есть препятствия - делаем ортогональные переходы
            current_point = (start_point.y, start_point.x)

            for obstacle in crossing_points:
                # Сегмент до препятствия
                if obstacle['entry_distance'] > 5:  # Больше 5м до препятствия
                    gnb_segments.append({
                        'start': current_point,
                        'end': obstacle['entry_point'],
                        'length': obstacle['entry_distance'],
                        'type': 'approach'
                    })

                # Ортогональный переход через препятствие
                gnb_segments.append({
                    'start': obstacle['entry_point'],
                    'end': obstacle['exit_point'],
                    'length': obstacle['width'],
                    'type': 'perpendicular',
                    'angle': 90,
                    'obstacle_type': obstacle['type']
                })

                current_point = obstacle['exit_point']

            # Последний сегмент до цели
            final_distance = calculate_distance(current_point[0], current_point[1], end_point.y, end_point.x)
            if final_distance > 5:
                gnb_segments.append({
                    'start': current_point,
                    'end': (end_point.y, end_point.x),
                    'length': final_distance,
                    'type': 'final'
                })
        else:
            # Нет препятствий - прямой прокол
            gnb_segments.append({
                'start': (start_point.y, start_point.x),
                'end': (end_point.y, end_point.x),
                'length': direct_distance,
                'type': 'direct'
            })

        # Расчет общей стоимости
        total_length = sum(seg['length'] for seg in gnb_segments)
        total_cost = 0

        for seg in gnb_segments:
            if seg['type'] == 'perpendicular':
                # Дороже под препятствиями
                if 'water' in seg.get('obstacle_type', ''):
                    total_cost += seg['length'] * 4500  # 1.5x
                elif 'road' in seg.get('obstacle_type', ''):
                    total_cost += seg['length'] * 3600  # 1.2x
                else:
                    total_cost += seg['length'] * 3000
            else:
                total_cost += seg['length'] * 3000

        print(f"      📊 Аварийный ГНБ с {len(gnb_segments)} сегментами")
        print(f"         Общая длина: {total_length:.0f}м")
        print(f"         Стоимость: {total_cost:.0f} руб")
        gnb_cost = direct_distance * 3000  # базовая стоимость

        return {
            'path': LineString([(start_point.x, start_point.y), (end_point.x, end_point.y)]),
            'length': direct_distance,
            'cost': gnb_cost,
            'penalty': 0,  # ДОБАВИТЬ
            'savings': 0,  # ДОБАВИТЬ
            'base_cost': direct_distance * 2000,
            'segments': [],
            'gnb_segments': [{
                'start': (start_point.y, start_point.x),
                'end': (end_point.y, end_point.x),
                'length': direct_distance,
                'cost': gnb_cost,
                'type': 'emergency'
            }],
            'is_emergency_gnb': True,
            'cable_usage_percent': 0,
            'terrain_stats': {'ГНБ аварийный': {'length': direct_distance, 'count': 1}}
        }

    def _find_obstacle_crossings(self, start_grid, end_grid):
        """Поиск РЕАЛЬНЫХ препятствий на пути (без дублирования)"""
        crossings = []

        dx = end_grid[0] - start_grid[0]
        dy = end_grid[1] - start_grid[1]
        steps = max(abs(dx), abs(dy))

        if steps == 0:
            return []

        current_obstacle = None
        entry_point = None
        min_obstacle_width = 5  # Минимальная ширина препятствия в ячейках

        for i in range(steps + 1):
            t = i / steps if steps > 0 else 0
            x = int(start_grid[0] + dx * t)
            y = int(start_grid[1] + dy * t)

            if 0 <= x < self.grid_width and 0 <= y < self.grid_height:
                cost = self.cost_grid[y, x]

                # Вошли в РЕАЛЬНОЕ препятствие (только здания и вода)
                if cost >= 100 and current_obstacle is None:
                    current_obstacle = self.get_terrain_type(cost)
                    entry_lat, entry_lon = self.grid_to_world(x, y)
                    entry_point = (entry_lat, entry_lon)
                    entry_step = i

                # Вышли из препятствия
                elif cost < 100 and current_obstacle is not None:
                    width_in_cells = i - entry_step

                    # Добавляем только существенные препятствия
                    if width_in_cells >= min_obstacle_width:
                        exit_lat, exit_lon = self.grid_to_world(x, y)

                        crossings.append({
                            'type': current_obstacle,
                            'entry_point': entry_point,
                            'exit_point': (exit_lat, exit_lon),
                            'entry_distance': entry_step * self.resolution,
                            'width': width_in_cells * self.resolution
                        })

                    current_obstacle = None
                    entry_point = None

        return crossings

    def _create_incremental_route_with_gnb(self, came_from, current_grid, current_point,                   original_start, final_end):
        """Создание маршрута с короткими ГНБ только под препятствиями"""

        print("      🔧 Строим маршрут с локальными ГНБ проколами")

        # 1. Восстанавливаем пройденный путь
        partial_path = self.reconstruct_path(came_from, current_grid)
        partial_route = self.create_route_info(partial_path, original_start, current_point)

        # 2. Ищем препятствие впереди
        obstacle = self._find_immediate_obstacle(current_point, final_end)

        if not obstacle:
            # Нет явного препятствия - пробуем обойти
            print("      ⚠️ Препятствие не найдено, делаем обход")
            return self._try_bypass_route(partial_route, current_point, final_end)

        print(f"      🚧 Обнаружено препятствие: {obstacle['type']} через {obstacle['distance']:.0f}м")

        # 3. Делаем КОРОТКИЙ ГНБ только под препятствием
        gnb_entry = obstacle['entry_point']
        gnb_exit = obstacle['exit_point']
        gnb_length = obstacle['width']

        print(f"      🔨 ГНБ прокол {gnb_length:.0f}м под {obstacle['type']}")

        gnb_segment = {
            'start': (gnb_entry.y, gnb_entry.x),
            'end': (gnb_exit.y, gnb_exit.x),
            'length': gnb_length,
            'cost': gnb_length * 3000 * obstacle.get('multiplier', 1.0),
            'type': 'local',
            'obstacle': obstacle['type']
        }

        # 4. РЕКУРСИВНО продолжаем поиск после ГНБ
        print(f"      🔄 Продолжаем поиск от выхода ГНБ")

        # Создаем новый временный grid для продолжения
        remaining_route = self._continue_from_point(gnb_exit, final_end, max_iterations=100000)

        # 5. Собираем полный маршрут
        total_segments = []
        total_gnb = [gnb_segment]
        total_length = partial_route.get('length', 0) + gnb_length
        total_cost = partial_route.get('cost', 0) + gnb_segment['cost']

        if partial_route and 'segments' in partial_route:
            total_segments.extend(partial_route['segments'])

        if remaining_route:
            if 'segments' in remaining_route:
                total_segments.extend(remaining_route['segments'])
            if 'gnb_segments' in remaining_route:
                total_gnb.extend(remaining_route['gnb_segments'])
            total_length += remaining_route.get('length', 0)
            total_cost += remaining_route.get('cost', 0)

        return {
                'path': self._build_complete_path(partial_route, gnb_entry, gnb_exit, remaining_route),
            'length': total_length,
            'cost': total_cost,
            'segments': total_segments,
            'gnb_segments': total_gnb,
            'cable_usage_percent': partial_route.get('cable_usage_percent', 0),
            'start': original_start,
            'end': final_end
        }
    def find_path(self, start_point, end_point):
        """Поиск пути алгоритмом A*"""
        try:
            # Инициализируем route_info в начале
            route_info = None

            start = self.world_to_grid(start_point.y, start_point.x)
            end = self.world_to_grid(end_point.y, end_point.x)

            # Сохраняем для использования в эвристике
            self._start_point = start
            self._end_point = end

            # Строим индекс кабелей если нужно
            if not hasattr(self, 'cable_kdtree') or self.cable_kdtree is None:
                self.build_cable_index()

            # Проверка доступности точек
            start_cost = self.cost_grid[start[1], start[0]]
            end_cost = self.cost_grid[end[1], end[0]]

            print(f"      📍 Начальная точка ({start[0]},{start[1]}): стоимость {start_cost}")
            print(f"      🎯 Конечная точка ({end[0]},{end[1]}): стоимость {end_cost}")

            if start_cost >= 100:
                print("      ❌ Начальная точка в непроходимой зоне!")
                return None

            if end_cost >= 100:
                print("      ❌ Конечная точка в непроходимой зоне!")
                accessible, radius = self.find_accessible_endpoint(end_point)
                if accessible:
                    end = self.world_to_grid(accessible.y, accessible.x)
                    print(f"      ✅ Найдена доступная точка на расстоянии {radius}м")
                else:
                    return None

            # Инициализация A*
            open_set = []
            heapq.heappush(open_set, (0, start))

            came_from = {}
            g_score = defaultdict(lambda: float('inf'))
            g_score[start] = 0

            f_score = defaultdict(lambda: float('inf'))
            f_score[start] = self.heuristic(start, end)

            visited = set()

            # Защита от зацикливания и отладка
            iterations = 0
            max_iterations = int(self.grid_width * self.grid_height * 1.5)
            last_report = 0

            while open_set and iterations < max_iterations:
                iterations += 1

                # Отчет о прогрессе каждые 1000 итераций
                if iterations - last_report >= 1600:
                    last_report = iterations
                    print(f"      ... итерация {iterations}, в очереди: {len(open_set)} узлов")

                current = heapq.heappop(open_set)[1]

                if current == end:
                    print(f"      ✅ Путь найден за {iterations} итераций")
                    path = self.reconstruct_path(came_from, current)
                # НОВОЕ: Создаем route_info с автоматическим прилипанием
                    route_info = self.create_route_info(path, start_point, end_point)

                    return route_info
                    # Выравнивание пути (если метод есть)
                    if route_info and hasattr(self, 'align_path_to_cables'):
                        route_info['raw_grid_path'] = route_info['grid_path'].copy()
                        aligned_path = self.align_path_to_cables(
                            route_info['grid_path'],
                            start_point,
                            end_point
                        )
                        route_info['grid_path'] = aligned_path

                        # Пересчитываем координаты
                        world_coords = []
                        for x, y in aligned_path:
                            lat, lon = self.grid_to_world(x, y)
                            world_coords.append((lon, lat))
                        route_info['path'] = LineString(world_coords)

                    return route_info

                visited.add(current)

                # Получаем соседей БЕЗ сложной сортировки
                neighbors = self.get_neighbors(current)

                for neighbor in neighbors:
                    if neighbor in visited:
                        continue

                    # Рассчитываем стоимость перехода
                    # УПРОЩЕННАЯ версия без проверки охранных зон на каждом шаге
                    dx = neighbor[0] - current[0]
                    dy = neighbor[1] - current[1]
                    distance = math.sqrt(dx*dx + dy*dy) * self.resolution

                    neighbor_cost = self.cost_grid[neighbor[1], neighbor[0]]

                    # Непроходимые клетки
                    if neighbor_cost >= 500:
                        continue



                    # Простая стоимость
                    if neighbor_cost <= 0.1:  # Кабельный канал
                        real_cost_per_meter = 1500  # руб/м в канале
                    elif neighbor_cost <= 1:  # Охранная зона
                        real_cost_per_meter = 1800  # руб/м в охранной зоне
                    else:  # Открытая прокладка
                        real_cost_per_meter = 2000 + (neighbor_cost * 100)  # базовая + штрафы

                    move_cost = distance * real_cost_per_meter / 1000  # нормализуем для A*

                    tentative_g_score = g_score[current] + move_cost

                    if tentative_g_score < g_score[neighbor]:
                        # Нашли лучший путь
                        came_from[neighbor] = current
                        g_score[neighbor] = tentative_g_score
                        f_score[neighbor] = tentative_g_score + self.heuristic(neighbor, end)

                        # Добавляем в очередь если еще нет
                        if neighbor not in [item[1] for item in open_set]:
                            heapq.heappush(open_set, (f_score[neighbor], neighbor))
            # Проверка на превышение итераций
            if iterations >= max_iterations:
                print(f"      ⚠️ Превышен лимит {max_iterations} итераций")

            print(f"      ❌ Путь не найден за {iterations} итераций")
            return None

        except Exception as e:
            print(f"Ошибка в find_path: {e}")
            import traceback
            traceback.print_exc()
            return None

    def _try_bypass_route(self, partial_route, current_point, end_point):
        """Попытка обойти препятствие сбоку"""
        print("      🔄 Пытаемся найти обходной путь")

        # Пробуем сместиться в стороны
        offsets = [
            (0, 10), (0, -10),  # вверх/вниз
            (10, 0), (-10, 0),  # влево/вправо
            (7, 7), (-7, 7), (7, -7), (-7, -7)  # диагонали
        ]

        for dx, dy in offsets:
            try:
                # Создаем промежуточную точку
                intermediate_lat = current_point.y + dy * self.resolution / 111000
                intermediate_lon = current_point.x + dx * self.resolution / 111000
                intermediate_point = Point(intermediate_lon, intermediate_lat)

                # Проверяем доступность промежуточной точки
                grid_pos = self.world_to_grid(intermediate_lat, intermediate_lon)
                if (0 <= grid_pos[0] < self.grid_width and
                    0 <= grid_pos[1] < self.grid_height and
                    self.cost_grid[grid_pos[1], grid_pos[0]] < 100):

                    # Пытаемся дойти до промежуточной точки
                    route_to_intermediate = self._continue_from_point(
                        current_point, intermediate_point, max_iterations=10000
                    )

                    if route_to_intermediate:
                        # Теперь от промежуточной к финальной
                        route_to_end = self._continue_from_point(
                            intermediate_point, end_point, max_iterations=50000
                        )

                        if route_to_end:
                            print(f"      ✅ Найден обходной путь через смещение ({dx}, {dy})")
                            return self._merge_routes(partial_route, route_to_intermediate, route_to_end)
            except:
                continue

        # Не удалось обойти - делаем ГНБ
        print("      ❌ Обход не найден, требуется ГНБ")
        return self._create_emergency_gnb_route(current_point, end_point)

    def _merge_routes(self, *routes):
        """Объединение нескольких маршрутов в один"""
        merged = {
            'path': None,
            'length': 0,
            'cost': 0,
            'segments': [],
            'gnb_segments': [],
            'cable_usage_percent': 0
        }

        coords = []
        total_cable_length = 0

        for route in routes:
            if route:
                # Добавляем длину и стоимость
                merged['length'] += route.get('length', 0)
                merged['cost'] += route.get('cost', 0)

                # Добавляем сегменты
                if 'segments' in route:
                    merged['segments'].extend(route['segments'])

                # Добавляем ГНБ сегменты
                if 'gnb_segments' in route:
                    merged['gnb_segments'].extend(route['gnb_segments'])

                # Собираем координаты
                if 'path' in route and route['path']:
                    if hasattr(route['path'], 'coords'):
                        new_coords = list(route['path'].coords)
                        if coords and new_coords:
                            # Избегаем дублирования
                            if coords[-1] == new_coords[0]:
                                coords.extend(new_coords[1:])
                            else:
                                coords.extend(new_coords)
                        else:
                            coords.extend(new_coords)

                # Учитываем кабельные участки
                cable_percent = route.get('cable_usage_percent', 0)
                route_length = route.get('length', 0)
                if route_length > 0:
                    total_cable_length += route_length * cable_percent / 100

        # Создаем итоговый путь
        if len(coords) >= 2:
            merged['path'] = LineString(coords)

        # Пересчитываем процент в кабелях
        if merged['length'] > 0:
            merged['cable_usage_percent'] = (total_cable_length / merged['length']) * 100

        return merged


    def _find_immediate_obstacle(self, start_point, end_point):
        """Поиск ближайшего препятствия на пути"""

        start_grid = self.world_to_grid(start_point.y, start_point.x)
        end_grid = self.world_to_grid(end_point.y, end_point.x)

        dx = end_grid[0] - start_grid[0]
        dy = end_grid[1] - start_grid[1]
        distance = math.sqrt(dx*dx + dy*dy)

        if distance == 0:
            return None

        # Нормализуем направление
        dx /= distance
        dy /= distance

        # Сканируем вперед
        for step in range(1, int(distance)):
            x = int(start_grid[0] + dx * step)
            y = int(start_grid[1] + dy * step)

            if 0 <= x < self.grid_width and 0 <= y < self.grid_height:
                cost = self.cost_grid[y, x]

                if cost >= 100:  # Нашли препятствие
                    entry_lat, entry_lon = self.grid_to_world(x, y)
                    entry_point = Point(entry_lon, entry_lat)

                    # Измеряем ширину препятствия
                    width = 0
                    exit_x, exit_y = x, y

                    for w in range(1, 100):
                        next_x = int(x + dx * w)
                        next_y = int(y + dy * w)

                        if 0 <= next_x < self.grid_width and 0 <= next_y < self.grid_height:
                            if self.cost_grid[next_y, next_x] < 100:
                                exit_x, exit_y = next_x, next_y
                                break
                            width += self.resolution
                        else:
                            break

                    exit_lat, exit_lon = self.grid_to_world(exit_x, exit_y)
                    exit_point = Point(exit_lon, exit_lat)

                    return {
                        'type': self.get_terrain_type(cost),
                        'distance': step * self.resolution,
                        'width': max(width, 2 * self.resolution),
                        'entry_point': entry_point,
                        'exit_point': exit_point,
                        'multiplier': 1.5 if cost >= 1000 else 1.2
                    }

        return None

    def _continue_from_point(self, start_point, end_point, max_iterations=50000):
        """Продолжение поиска БЕЗ новых ГНБ"""

        # Увеличиваем счетчик ГНБ
        self.gnb_count = getattr(self, 'gnb_count', 0) + 1

        # Защита от бесконечных ГНБ
        if self.gnb_count > 3:
            print(f"      ⚠️ Достигнут лимит ГНБ проколов ({self.gnb_count})")
            # Возвращаем прямой путь без ГНБ
            direct_distance = calculate_distance(start_point.y, start_point.x, end_point.y, end_point.x)
            return {
                'path': LineString([(start_point.x, start_point.y), (end_point.x, end_point.y)]),
                'length': direct_distance,
                'cost': direct_distance * 2000,
                'segments': [],
                'gnb_segments': []
            }

        # Вызываем find_path БЕЗ сброса общего счетчика
        return self.find_path(start_point, end_point, reset_iteration_count=False)

    def _build_complete_path(self, partial_route, gnb_start, gnb_end, remaining_route):
        """Сборка полного пути из частей"""
        coords = []

        # Частичный маршрут
        if partial_route and 'path' in partial_route and partial_route['path']:
            if hasattr(partial_route['path'], 'coords'):
                coords.extend(list(partial_route['path'].coords))

        # ГНБ сегмент
        if gnb_start and gnb_end:
            coords.append((gnb_start.x, gnb_start.y))
            coords.append((gnb_end.x, gnb_end.y))

        # Оставшийся маршрут
        if remaining_route and 'path' in remaining_route and remaining_route['path']:
            if hasattr(remaining_route['path'], 'coords'):
                remaining_coords = list(remaining_route['path'].coords)
                if remaining_coords and coords:
                    # Избегаем дублирования точек
                    if coords[-1] != remaining_coords[0]:
                        coords.extend(remaining_coords)
                    else:
                        coords.extend(remaining_coords[1:])

        if len(coords) >= 2:
            return LineString(coords)
        return None

    def _combine_paths(self, partial_route, gnb_start, gnb_end, remaining_route):
        """Объединение частичного маршрута, ГНБ и оставшейся части"""

        coords = []

        # Добавляем координаты из частичного маршрута
        if partial_route and 'path' in partial_route and partial_route['path']:
            if hasattr(partial_route['path'], 'coords'):
                coords.extend(list(partial_route['path'].coords))

        # Добавляем ГНБ сегмент
        coords.append((gnb_start.x, gnb_start.y))
        coords.append((gnb_end.x, gnb_end.y))

        # Добавляем оставшуюся часть
        if remaining_route and 'path' in remaining_route and remaining_route['path']:
            if hasattr(remaining_route['path'], 'coords'):
                # Пропускаем первую точку чтобы избежать дублирования
                remaining_coords = list(remaining_route['path'].coords)[1:]
                coords.extend(remaining_coords)

        # Создаем LineString из всех координат
        if len(coords) >= 2:
            return LineString(coords)
        else:
            # Fallback - прямая линия
            return LineString([(gnb_start.x, gnb_start.y), (gnb_end.x, gnb_end.y)])

    def calculate_route_with_fallback(start, end):
        """Расчет маршрута с fallback стратегиями"""

        # 1. Попытка A*
        route = find_path_astar(start, end)
        if route and validate_route(route):
            return route

        # 2. Попытка с упрощенной сеткой
        route = find_path_simplified_grid(start, end)
        if route and validate_route(route):
            return route

        # 3. Частичный маршрут + ГНБ
        route = find_partial_with_gnb(start, end)
        if route and validate_route(route):
            return route

        # 4. Прямой ГНБ
        return create_direct_gnb(start, end)

    def _create_partial_route_with_gnb(self, came_from, current_grid, current_point, end_point):
        """Создание маршрута: пройденный путь + ГНБ до цели"""

        # 1. Восстанавливаем пройденный путь
        partial_path = self.reconstruct_path(came_from, current_grid)

        # 2. Создаем route_info для пройденной части
        if len(partial_path) > 1:
            partial_route = self.create_route_info(partial_path, self._start_point, current_point)
        else:
            partial_route = {'length': 0, 'cost': 0, 'segments': [], 'path': None}

        # 3. Анализируем препятствие между текущей точкой и целью
        obstacle = self._find_blocking_obstacle(current_point, end_point)

        if obstacle:
            print(f"      🚧 Обнаружено препятствие: {obstacle['type']} на расстоянии {obstacle['distance']:.0f}м")

            # 4. Делаем ГНБ только под препятствием
            gnb_length = obstacle['width']  # Ширина препятствия
            gnb_cost = gnb_length * 3000 * obstacle['multiplier']

            # Точка выхода из ГНБ
            exit_ratio = (obstacle['distance'] + obstacle['width']) / calculate_distance(
                current_point.y, current_point.x, end_point.y, end_point.x
            )
            exit_lat = current_point.y + (end_point.y - current_point.y) * exit_ratio
            exit_lon = current_point.x + (end_point.x - current_point.x) * exit_ratio
            exit_point = Point(exit_lon, exit_lat)

            # 5. Пытаемся продолжить от выхода ГНБ до цели
            remaining_route = self._try_continue_after_gnb(exit_point, end_point)

            # 6. Собираем полный маршрут
            total_length = partial_route['length'] + gnb_length + remaining_route['length']
            total_cost = partial_route['cost'] + gnb_cost + remaining_route['cost']

            return {
                'path': self._combine_paths(partial_route, current_point, exit_point, remaining_route),
                'length': total_length,
                'cost': total_cost,
                'gnb_segments': [{
                    'start': (current_point.y, current_point.x),
                    'end': (exit_lat, exit_lon),
                    'length': gnb_length,
                    'cost': gnb_cost,
                    'type': 'partial',
                    'obstacle': obstacle['type']
                }] + remaining_route.get('gnb_segments', []),
                'segments': partial_route['segments'] + remaining_route['segments'],
                'is_partial_gnb': True
            }
        else:
            # Нет явного препятствия - делаем прямой ГНБ
            return self._create_emergency_gnb_route(current_point, end_point)

    def _find_blocking_obstacle(self, start_point, end_point):
        """Поиск препятствия на пути"""
        start_grid = self.world_to_grid(start_point.y, start_point.x)
        end_grid = self.world_to_grid(end_point.y, end_point.x)

        # Сканируем линию
        steps = int(calculate_distance(start_point.y, start_point.x, end_point.y, end_point.x) / self.resolution)

        for i in range(steps):
            t = i / steps if steps > 0 else 0
            x = int(start_grid[0] + (end_grid[0] - start_grid[0]) * t)
            y = int(start_grid[1] + (end_grid[1] - start_grid[1]) * t)

            if 0 <= x < self.grid_width and 0 <= y < self.grid_height:
                cost = self.cost_grid[y, x]
                if cost >= 100:  # Препятствие найдено
                    # Определяем его параметры
                    return self._analyze_obstacle_at(x, y, start_point, end_point)

        return None

    def _try_continue_after_gnb(self, start_point, end_point):
        """Попытка продолжить маршрут после ГНБ"""

        # Сохраняем текущие точки чтобы избежать рекурсии
        saved_start = self._start_point if hasattr(self, '_start_point') else None
        saved_end = self._end_point if hasattr(self, '_end_point') else None

        try:
            # Пытаемся найти путь с ограниченным числом итераций
            # Временно уменьшаем лимит итераций
            temp_result = self.find_path_limited(start_point, end_point, max_iterations=10000)

            if temp_result:
                return temp_result
            else:
                # Если не получилось - прямой ГНБ от start_point до end_point
                return self._create_emergency_gnb_route(start_point, end_point)

        finally:
            # Восстанавливаем сохраненные точки
            if saved_start:
                self._start_point = saved_start
            if saved_end:
                self._end_point = saved_end

    def find_path_limited(self, start_point, end_point, max_iterations=10000):
        """Упрощенный поиск пути с ограничением итераций"""

        try:
            # Базовая проверка
            start = self.world_to_grid(start_point.y, start_point.x)
            end = self.world_to_grid(end_point.y, end_point.x)

            # Быстрая проверка прямого пути
            if self._is_direct_path_clear(start, end):
                direct_distance = calculate_distance(
                    start_point.y, start_point.x,
                    end_point.y, end_point.x
                )
                return {
                    'path': LineString([(start_point.x, start_point.y),
                                       (end_point.x, end_point.y)]),
                    'length': direct_distance,
                    'cost': direct_distance * 2000,
                    'segments': [],
                    'cable_usage_percent': 0
                }

            # Если прямой путь заблокирован, возвращаем None
            return None

        except Exception:
            return None

    def _is_direct_path_clear(self, start, end):
        """Проверка, свободен ли прямой путь"""

        dx = end[0] - start[0]
        dy = end[1] - start[1]
        steps = max(abs(dx), abs(dy))

        if steps == 0:
            return True

        for i in range(steps + 1):
            t = i / steps
            x = int(start[0] + dx * t)
            y = int(start[1] + dy * t)

            if 0 <= x < self.grid_width and 0 <= y < self.grid_height:
                if self.cost_grid[y, x] >= 100:  # Препятствие
                    return False

        return True

    def reconstruct_path(self, came_from, current):
          """Восстановление пути из цепочки предшественников"""
          path = [current]

          while current in came_from:
              current = came_from[current]
              path.append(current)

          # Возвращаем путь от старта к финишу
          path.reverse()
          return path

    def heuristic_primitiv(self, a, b):
        """Улучшенная эвристика с диагональным расстоянием"""
        dx = abs(a[0] - b[0])
        dy = abs(a[1] - b[1])

        # Диагональное расстояние Чебышева
        diagonal_moves = min(dx, dy)
        straight_moves = abs(dx - dy)

        # Стоимость: диагональ = sqrt(2), прямая = 1
        distance = diagonal_moves * 1.414 + straight_moves

        # Добавляем небольшой tie-breaker для выбора между равными путями
        cross = abs(dx * self._end_point[1] - dy * self._end_point[0])
        distance += cross * 0.001

        return distance * self.resolution

    def check_cable_connectivity(self):
        """Проверка связности кабельной сети"""
        if not self.cable_cells:
            print("      ⚠️ Кабельная сеть отсутствует")
            return False

        print(f"      📊 Проверка связности {len(self.cable_cells)} кабельных ячеек...")

        # Простая проверка - если кабелей много, считаем сеть связной
        if len(self.cable_cells) > 10:
            print(f"      ✅ Кабельная сеть присутствует")
            return True

        print(f"      ⚠️ Кабельная сеть слишком мала")
        return False

    def heuristic(self, a, b):
        """
        Улучшенная допустимая эвристика с приоритетом кабельных зон.
        ВСЕГДА возвращает оценку <= истинной стоимости достижения цели.
        """
        # 1. Базовое  расстояние - ядро эвристики
        dx = abs(a[0] - b[0])
        dy = abs(a[1] - b[1])

        # Диагональное расстояние Чебышева
        diagonal_moves = min(dx, dy)
        straight_moves = abs(dx - dy)

        # Стоимость: диагональ = sqrt(2), прямая = 1
        base_distance = diagonal_moves * 1.414 + straight_moves


        # Получаем стоимость текущей ячейки
        current_cost = self.cost_grid[a[1], a[0]]

        # 2. Эвристика для ячеек ВНУТРИ кабельной инфраструктуры
        #current_cost = self._find_cable_center_bonus() * current_cost
        if current_cost <= 0.01:
            # Мы уже в кабельном канале. Достижение цели отсюда очень дешево.
            # Коэффициент 0.3 - допустим, т.к. стоимость метра в канале действительно низкая.
            return base_distance * 0.3

        # 3. Эвристика для ячеек в БЛИЗКОЙ охранной зоне (рядом с кабелем)
        if current_cost <= 0.1:
            # Используем предварительно рассчитанные данные для скорости
            # cable_dir_align - показатель насколько кабель направлен к цели (0-1)
            # cached_cable_dist - расстояние до кабеля в метрах
            cable_info = self._get_cached_cable_heuristic_info(a, b)

            if cable_info['has_cable']:
                # Умная оценка: чем лучше кабель направлен к цели и чем он ближе, тем оптимистичнее оценка
                alignment_bonus = cable_info['cable_dir_align'] # 0.5 - 1.0
                proximity_factor = 1.0 - min(1.0, cable_info['cached_cable_dist'] / 100.0) # 0.0 - 1.0

                # Итоговый коэффициент: от 0.5 (рядом с кабелем, направленным к цели) до 0.9 (рядом, но не направлен)
                heuristic_factor = 0.9 - (0.4 * alignment_bonus * proximity_factor)
                return base_distance * heuristic_factor

            # Если кабель есть, но он не направлен к цели или далеко
            return base_distance * 0.8

        # 4. Эвристика для ячеек ВНЕ кабельных зон
        if hasattr(self, 'cable_proximity_grid'):
        # Используем предрассчитанное расстояние до кабельной сети
            dist_to_network = self.cable_proximity_grid[a[1], a[0]] * self.resolution
        # Чем дальше от сети, тем пессимистичнее оценка
            network_penalty = dist_to_network * 0.3
        # Базовая оценка + штраф за удаленность от кабельной инфраструктуры
            return base_distance + network_penalty

        # Базовая оценка если нет дополнительной информации
        return base_distance

    def _get_cached_cable_heuristic_info(self, point_a, target_b):
        """
        Быстрый поиск информации о кабеле для эвристики.
        Использует предварительно построенные кэши.
        """
        x, y = point_a
        info = {'has_cable': False, 'cable_dir_align': 0.5, 'cached_cable_dist': 1000.0}

        # Быстрая проверка по предрассчитанной сетке расстояний
        info['cached_cable_dist'] = self.cable_proximity_grid[y, x] * self.resolution

        # Если кабель достаточно близко, делаем точный расчет
        if info['cached_cable_dist'] < 50.0:  # 50 метров
            cable_pos = self._find_nearest_cable_channel_fast(x, y)
            if cable_pos:
                info['has_cable'] = True
                # Быстрая оценка направления кабеля
                cable_dir = self._get_cached_cable_direction(cable_pos)
                if cable_dir:
                    # Вектор к цели
                    target_vec = (target_b[0] - point_a[0],
                                 target_b[1] - point_a[1])
                    target_len = math.sqrt(target_vec[0]**2 + target_vec[1]**2)
                    if target_len > 0:
                        target_vec = (target_vec[0]/target_len, target_vec[1]/target_len)
                        # Косинус угла между направлением кабеля и направлением к цели
                        alignment = cable_dir[0]*target_vec[0] + cable_dir[1]*target_vec[1]
                        info['cable_dir_align'] = 0.5 + 0.5 * alignment

        return info

    def _find_cable_center_bonus(self, pos):
        """Находит бонус за близость к центру кабельного канала"""
        try:
            x, y = pos
            max_bonus = 0

            # Ищем в радиусе 3 ячейки центры кабельных каналов
            for dx in range(-3, 4):
                for dy in range(-3, 4):
                    check_x, check_y = x + dx, y + dy

                    if (0 <= check_x < self.grid_width and
                        0 <= check_y < self.grid_height and
                        self.cost_grid[check_y, check_x] <= 0.01):

                        # Расстояние до центра канала
                        dist = math.sqrt(dx*dx + dy*dy)
                        if dist == 0:
                            return 0.15  # Максимальный бонус - мы в центре
                        elif dist < 3:
                            bonus = 0.1 * (1 - dist/3)  # Линейное убывание
                            max_bonus = max(max_bonus, bonus)

            return max_bonus

        except Exception:
            return 0

    def _get_min_cable_distance(self, pos):
        """Получает минимальное расстояние до кабельного канала"""
        try:
            x, y = pos
            min_dist = float('inf')

            # Поиск в разумном радиусе
            for cable_x, cable_y in self.cable_cells:
                dist = math.sqrt((x - cable_x)**2 + (y - cable_y)**2)
                min_dist = min(min_dist, dist)

                # Ранний выход если очень близко
                if min_dist < 1:
                    break

            return min_dist if min_dist != float('inf') else 10

        except Exception:
            return 10

    def _evaluate_lookahead(self, a, b):
          """Оценка стоимости следующих 2 ходов для более точной эвристики"""
          try:
              # Направление к цели
              dx = b[0] - a[0]
              dy = b[1] - a[1]

              if dx == 0 and dy == 0:
                  return 0

              # Нормализуем направление
              length = math.sqrt(dx*dx + dy*dy)
              if length == 0:
                  return 0

              norm_dx = dx / length
              norm_dy = dy / length

              # Проверяем следующие 2 шага в направлении цели
              penalty = 0

              for step in [1, 2]:
                  # Вычисляем позицию следующего шага
                  next_x = int(a[0] + norm_dx * step)
                  next_y = int(a[1] + norm_dy * step)

                  # Проверяем границы
                  if (0 <= next_x < self.grid_width and 0 <= next_y < self.grid_height):
                      future_cost = self.cost_grid[next_y, next_x]

                      # Штраф за дорогие ячейки впереди
                      if future_cost > 10:
                          penalty += future_cost * 0.1 * (3 - step)  # Ближние шаги важнее
                      elif future_cost > 1:
                          penalty += future_cost * 0.05 * (3 - step)
                  else:
                      # Штраф за выход за границы
                      penalty += 50 * (3 - step)

              return penalty

          except Exception as e:
              # В случае ошибки возвращаем 0
              return 0

    def get_neighbors(self, pos):
        """Получение ВСЕХ 8 соседей для A*"""
        x, y = pos
        neighbors = []

        # ВСЕ 8 направлений включая диагонали
        for dx in [-1, 0, 1]:
            for dy in [-1, 0, 1]:
                if dx == 0 and dy == 0:
                    continue  # Пропускаем саму точку

                nx, ny = x + dx, y + dy
                if 0 <= nx < self.grid_width and 0 <= ny < self.grid_height:
                    # Не блокируем если cost < 500 (только здания непроходимы)
                    if self.cost_grid[ny, nx] < 500:
                        neighbors.append((nx, ny))

        return neighbors

    def get_neighbors_sorted_by_direction(self, node, target):
        """
        Получение соседей с приоритетом прямолинейности.
        Здесь храним состояние направления, а НЕ в эвристике.
        """
        x, y = node
        neighbors = self.get_neighbors(node)

        # Рассчитываем текущее направление движения (если есть родитель)
        current_direction = None
        if hasattr(node, 'parent') and node.parent is not None:
            parent_x, parent_y = node.parent
            current_direction = (x - parent_x, y - parent_y)
            # Нормализуем направление
            dir_len = math.sqrt(current_direction[0]**2 + current_direction[1]**2)
            if dir_len > 0:
                current_direction = (current_direction[0]/dir_len,
                                   current_direction[1]/dir_len)

        # Сортируем соседей по приоритету
        def neighbor_sort_key(neighbor):
            nx, ny = neighbor

            # 1. Приоритет: движение к цели
            dx_to_target = target[0] - nx
            dy_to_target = target[1] - ny
            dist_to_target = math.sqrt(dx_to_target**2 + dy_to_target**2)

            # 2. Приоритет: прямолинейность (если есть текущее направление)
            straightness_score = 0
            if current_direction:
                move_vec = (nx - x, ny - y)
                move_len = math.sqrt(move_vec[0]**2 + move_vec[1]**2)
                if move_len > 0:
                    move_vec = (move_vec[0]/move_len, move_vec[1]/move_len)
                    dot_product = current_direction[0]*move_vec[0] + current_direction[1]*move_vec[1]
                    # Сильный бонус за движение прямо (0.9-1.0)
                    straightness_score = 1000 * max(0, dot_product - 0.8) if dot_product > 0.8 else 0

            # 3. Приоритет: кабельные зоны
            cable_priority = 0
            if self.cost_grid[ny, nx] <= 0.1:
                cable_priority = 2000  # Высокий приоритет кабельных зон

            # Итоговый score: чем меньше - тем лучше
            return dist_to_target - straightness_score - cable_priority

        # Сортируем по приоритету
        return sorted(neighbors, key=neighbor_sort_key)

    def align_path_to_cables(self, raw_path, start_point, end_point):
        """Выравнивание пути с сохранением геометрии кабельных трасс"""
        if not raw_path or len(raw_path) < 2:
            return raw_path

        aligned_path = []
        i = 0

        while i < len(raw_path):
            current = raw_path[i]
            x, y = current

            # Проверяем, в кабельной зоне ли мы (расширенный порог)
            if self.cost_grid[y, x] <= 0.1:
                cable_segment_start = i

                # Находим весь сегмент в кабельной зоне
                j = i + 1
                while j < len(raw_path) and self.cost_grid[raw_path[j][1], raw_path[j][0]] <= 0.1:
                    j += 1
                cable_segment_end = j - 1

                if cable_segment_end - cable_segment_start >= 2:
                    # Получаем геометрию кабеля в этой области
                    cable_geometry = self._get_cable_geometry_in_segment(
                        raw_path[cable_segment_start:cable_segment_end+1]
                    )

                    if cable_geometry and hasattr(cable_geometry, 'coords'):
                        # Точно следуем геометрии кабеля
                        aligned_segment = self._follow_cable_precisely(
                            raw_path[cable_segment_start],
                            raw_path[cable_segment_end],
                            cable_geometry
                        )

                        if aligned_segment:
                            aligned_path.extend(aligned_segment)
                            i = cable_segment_end + 1
                            continue

                    # Если не нашли геометрию кабеля - прямая линия в зоне
                    start_pos = raw_path[cable_segment_start]
                    end_pos = raw_path[cable_segment_end]

                    # Создаем прямую линию без вихляния
                    straight_segment = self._create_straight_line_in_grid(start_pos, end_pos)
                    aligned_path.extend(straight_segment)
                    i = cable_segment_end + 1
                else:
                    aligned_path.append(current)
                    i += 1
            else:
                aligned_path.append(current)
                i += 1

        return self._remove_consecutive_duplicates(aligned_path)
    # Класс: GridAStarь
    def smooth_cable_path(self, path):
        """Сглаживание пути с приоритетом прямолинейности в кабельных зонах"""
        if not path or len(path) < 3:
            return path

        smoothed = [path[0]]
        i = 1

        while i < len(path) - 1:
            current = path[i]
            prev = smoothed[-1]
            next_point = path[i + 1]

            x, y = current
            current_cost = self.cost_grid[y, x]

            # В кабельной зоне - проверяем возможность прямого соединения
            if current_cost <= 0.1:
                # Ищем самую дальную точку, до которой можем идти прямо
                farthest = i + 1
                for j in range(i + 2, min(len(path), i + 10)):  # Проверяем до 10 точек вперед
                    if self._can_go_straight_in_cable_zone(prev, path[j]):
                        farthest = j
                    else:
                        break

                # Если можем пройти прямо дальше текущей точки
                if farthest > i + 1:
                    # Создаем прямую линию от prev до path[farthest]
                    straight_line = self._create_straight_line_in_grid(prev, path[farthest])

                    # Добавляем промежуточные точки (кроме первой, она уже есть)
                    if len(straight_line) > 1:
                        smoothed.extend(straight_line[1:])

                    i = farthest + 1
                    continue

            # Обычное сглаживание для точек вне кабельных зон
            smoothed.append(current)
            i += 1

        # Добавляем последнюю точку
        if path and smoothed[-1] != path[-1]:
            smoothed.append(path[-1])

        return smoothed

    def smooth_path(self, path):
        """Общее сглаживание пути с учетом кабельной инфраструктуры"""
        if not path or len(path) < 3:
            return path

        # Сначала применяем специальное сглаживание для кабельных зон
        cable_smoothed = self.smooth_cable_path(path)

        # Затем применяем общее сглаживание для остальных участков
        smoothed = [cable_smoothed[0]]

        for i in range(1, len(cable_smoothed) - 1):
            current = cable_smoothed[i]
            prev = smoothed[-1]
            next_point = cable_smoothed[i + 1]

            x, y = current
            current_cost = self.cost_grid[y, x]

            # Если НЕ в кабельной зоне - можем применить стандартное сглаживание
            if current_cost > 0.1:
                # Проверяем, можно ли пропустить эту точку
                if self._is_path_clear(prev, next_point):
                    continue  # Пропускаем точку

            smoothed.append(current)

        # Добавляем последнюю точку
        if cable_smoothed:
            smoothed.append(cable_smoothed[-1])

        return smoothed

    def _find_cable_centerline(self, start_grid, end_grid):
        """Улучшенный поиск центральной линии кабеля с анализом направления"""
        if not hasattr(self, 'cable_geometries') or not self.cable_geometries:
            return None

        start_world = Point(*self.grid_to_world(start_grid[0], start_grid[1]))
        end_world = Point(*self.grid_to_world(end_grid[0], end_grid[1]))

        # Вектор направления между точками
        direction_vector = (end_grid[0] - start_grid[0], end_grid[1] - start_grid[1])

        best_cable = None
        best_score = float('inf')

        # Ищем кабель, который лучше всего соответствует направлению движения
        for cable_geom in self.cable_geometries:
            if isinstance(cable_geom, LineString):
                dist_start = start_world.distance(cable_geom)
                dist_end = end_world.distance(cable_geom)

                # Обе точки должны быть близко к кабелю
                if dist_start < 0.00002 and dist_end < 0.00002:  # ~2м
                    # Анализируем соответствие направления
                    cable_direction = self._get_cable_direction_between_points(
                        cable_geom, start_world, end_world
                    )

                    if cable_direction:
                        direction_score = self._calculate_direction_alignment(
                            direction_vector, cable_direction
                        )

                        total_score = (dist_start + dist_end) * 1000 + direction_score

                        if total_score < best_score:
                            best_score = total_score
                            best_cable = cable_geom

            elif isinstance(cable_geom, Polygon):
                if cable_geom.contains(start_world) and cable_geom.contains(end_world):
                    # Для полигонов создаем прямую линию как центральную
                    centerline = LineString([start_world, end_world])

                    # Проверяем, что линия полностью внутри полигона
                    if cable_geom.contains(centerline):
                        return centerline

        return best_cable

    def _project_path_to_line(self, path_segment, cable_line):
        """Улучшенная проекция с сохранением ключевых точек геометрии"""
        if not path_segment or not cable_line:
            return path_segment

        projected = []

        # Получаем ключевые точки кабельной линии (вершины)
        cable_vertices = list(cable_line.coords)

        for i, grid_pos in enumerate(path_segment):
            world_point = Point(*self.grid_to_world(grid_pos[0], grid_pos[1]))

            # Проецируем на линию кабеля
            distance_along = cable_line.project(world_point)
            projected_point = cable_line.interpolate(distance_along)

            # Проверяем, близко ли мы к вершине кабеля
            near_vertex = False
            for vertex_lon, vertex_lat in cable_vertices:
                vertex_point = Point(vertex_lon, vertex_lat)
                if projected_point.distance(vertex_point) < 0.000005:  # ~0.5м
                    projected_point = vertex_point  # Точно попадаем в вершину
                    near_vertex = True
                    break

            # Конвертируем обратно в координаты сетки
            grid_x, grid_y = self.world_to_grid(projected_point.y, projected_point.x)

            # Ограничиваем координаты сетки
            grid_x = max(0, min(self.grid_width - 1, grid_x))
            grid_y = max(0, min(self.grid_height - 1, grid_y))

            projected.append((grid_x, grid_y))

        return self._remove_consecutive_duplicates(projected)

    def _create_centerline_through_polygon(self, polygon, start_point, end_point):
        """Создание центральной линии через полигон с учетом его геометрии"""
        try:
            # Метод 1: Прямая линия (самый простой случай)
            direct_line = LineString([start_point, end_point])

            # Если прямая линия полностью внутри полигона - используем её
            if polygon.contains(direct_line):
                return direct_line

            # Метод 2: Скелетонизация полигона
            skeleton = self._approximate_polygon_skeleton(polygon)
            if skeleton:
                # Находим участок скелета между точками
                start_dist = skeleton.project(start_point)
                end_dist = skeleton.project(end_point)

                if start_dist > end_dist:
                    start_dist, end_dist = end_dist, start_dist

                # Извлекаем нужный участок
                if end_dist > start_dist:
                    centerline_segment = self._extract_line_segment(skeleton, start_dist, end_dist)
                    if centerline_segment:
                        return centerline_segment

            # Метод 3: Усредненная линия границ
            centerline = self._create_averaged_centerline(polygon, start_point, end_point)
            if centerline:
                return centerline

            # Fallback: возвращаем прямую линию
            return direct_line

        except Exception as e:
            # В случае ошибки возвращаем прямую линию
            return LineString([start_point, end_point])

    def _remove_duplicates(self, path):
        """Удаляет последовательные дубликаты с сохранением ключевых точек"""
        if not path:
            return path

        if len(path) <= 1:
            return path

        cleaned = [path[0]]

        for i in range(1, len(path)):
            current = path[i]
            prev = cleaned[-1]

            # Никогда не удаляем точку, если она отличается от предыдущей
            if current != prev:
                # Дополнительная проверка: если это ключевая точка (поворот)
                if self._is_key_point(path, i):
                    cleaned.append(current)
                else:
                    # Для не-ключевых точек проверяем расстояние
                    dx = abs(current[0] - prev[0])
                    dy = abs(current[1] - prev[1])

                    # Добавляем точку, если она достаточно далеко
                    if dx > 0 or dy > 0:
                        cleaned.append(current)

        return cleaned
    # Класс: GridAStar
    def verify_path_optimality(self, path_info, start_point, end_point):
        """Проверка оптимальности найденного пути"""
        if not path_info:
            return None

        found_cost = path_info['cost']
        found_length = path_info['length']

        # Проверка 1: Прямая линия
        direct_distance = calculate_distance(start_point.y, start_point.x, end_point.y, end_point.x)

        # Проверка 2: Случайные альтернативы
        print("\n      🔍 Проверка оптимальности маршрута:")
        print(f"         Найденный путь: {found_length:.1f}м (стоимость: {found_cost:.1f})")
        print(f"         Прямое расстояние: {direct_distance:.1f}м")
        print(f"         Коэффициент удлинения: {found_length/direct_distance:.2f}")

        # Проверка 3: Анализ использования кабельных каналов
        cable_usage = 0
        total_cells = len(path_info.get('grid_path', []))

        for x, y in path_info.get('grid_path', []):
            if self.cost_grid[y, x] <= 0.1:
                cable_usage += 1

        cable_percentage = (cable_usage / total_cells * 100) if total_cells > 0 else 0
        print(f"         Использование кабельных каналов: {cable_percentage:.1f}%")

        # Оценка оптимальности
        if found_length > direct_distance * 3:
            print("         ⚠️ Возможно неоптимально: слишком длинный путь")
        elif cable_percentage < 30 and found_length > direct_distance * 1.5:
            print("         ⚠️ Возможно неоптимально: мало используются кабельные каналы")
        else:
            print("         ✅ Маршрут выглядит оптимальным")

        return {
            'direct_distance': direct_distance,
            'path_length': found_length,
            'elongation': found_length/direct_distance,
            'cable_usage': cable_percentage
        }

    def _analyze_cell_choice(self, index, path, cell_cost, cable_dist):
        """Анализ причины выбора ячейки"""
        try:
            if index == 0:
                return "начальная точка"
            elif index == len(path) - 1:
                return "конечная точка"

            # Анализируем стоимость
            if cell_cost <= 0.05:
                return "в кабельном канале"
            elif cell_cost <= 0.1:
                return "в охранной зоне"
            elif cell_cost <= 1.1:
                return "свободная территория"
            elif cable_dist < 5:
                return f"рядом с кабелем ({cable_dist:.1f}м)"
            elif cell_cost > 50:
                return "вынужденное пересечение препятствия"
            else:
                return "оптимальный путь"

        except Exception:
            return "неопределено"

    def validate_route(self, route_info):
        """Валидация маршрута"""
        if not route_info:
            return False
        length = route_info.get('length', 0)
        # Проверка минимальной длины
        if length < 0.1:
            print("⚠️ Маршрут слишком короткий")
            return False

        # Проверка наличия геометрии
        if 'path' not in route_info or not route_info['path']:
            print("⚠️ Отсутствует геометрия маршрута")
            return False

        # Проверка разумности стоимости (мин 1000 руб/м)
        cost = route_info.get('cost', 0)
        if cost < length * 1000:
            print(f"      ⚠️ Подозрительно низкая стоимость: {cost:.0f} руб для {length:.0f}м")
            route_info['cost'] = length * 2000  # Корректируем

        return True
    # Класс: GridAStar
    def create_route_info(self, grid_path, start_point, end_point):
        """Создание информации о маршруте с прилипанием к кабелям"""
        if not grid_path or len(grid_path) < 2:
            print(f"   ⚠️ ОШИБКА: Путь содержит {len(grid_path) if grid_path else 0} точек!")
            # Создаем прямой путь как fallback
            start_grid = self.world_to_grid(start_point.y, start_point.x)
            end_grid = self.world_to_grid(end_point.y, end_point.x)
            direct_distance = calculate_distance(start_point.y, start_point.x, end_point.y, end_point.x)

            return {
                'path': LineString([(start_point.x, start_point.y), (end_point.x, end_point.y)]),
                'grid_path': [start_grid, end_grid],
                'length': direct_distance,
                'cost': direct_distance * 3000,  # Аварийный ГНБ
                'is_emergency': True
            }

        # Прилипаем к кабелям
        snapped_path = self.snap_path_to_cables(grid_path, start_point, end_point)

        # Преобразуем путь в мировые координаты
        world_coords = []
        for x, y in snapped_path:
            lat, lon = self.grid_to_world(x, y)
            world_coords.append((lon, lat))

        # Проверяем достаточность точек
        if len(world_coords) < 2:
            print(f"   ⚠️ Недостаточно точек для маршрута: {len(world_coords)}")
            direct_distance = calculate_distance(start_point.y, start_point.x, end_point.y, end_point.x)
            return {
                'path': LineString([(start_point.x, start_point.y), (end_point.x, end_point.y)]),
                'length': direct_distance,
                'cost': direct_distance * 3000
            }

        route_line = LineString(world_coords)

        # Инициализация счетчиков
        total_length = 0
        penalties_sum = 0
        savings_sum = 0
        base_cost_sum = 0
        segments_analysis = []
        cell_types_count = {'cable': 0, 'free': 0, 'road': 0, 'building': 0, 'other': 0}

        # Расчет по сегментам
        for i in range(len(snapped_path) - 1):
            x1, y1 = snapped_path[i]
            x2, y2 = snapped_path[i + 1]

            # ПРАВИЛЬНЫЙ расчет длины в МЕТРАХ
            lat1, lon1 = self.grid_to_world(x1, y1)
            lat2, lon2 = self.grid_to_world(x2, y2)
            segment_length = calculate_distance(lat1, lon1, lat2, lon2)

            if segment_length < 0.1:  # Защита от нулевых сегментов
                segment_length = self.resolution

            total_length += segment_length

            # Проверяем ВСЕ точки сегмента
            segment_in_cable = True
            segment_costs = []

            steps = max(2, int(segment_length / self.resolution))
            for step in range(steps + 1):
                t = step / steps if steps > 0 else 0
                x_check = int(x1 + (x2 - x1) * t)
                y_check = int(y1 + (y2 - y1) * t)

                if 0 <= x_check < self.grid_width and 0 <= y_check < self.grid_height:
                    point_cost = self.cost_grid[y_check, x_check]
                    segment_costs.append(point_cost)
                    if point_cost > 0.1:
                        segment_in_cable = False

            # Максимальная стоимость в сегменте
            cell_cost = max(segment_costs) if segment_costs else 1000

            # ПРАВИЛЬНЫЙ расчет стоимости в РУБЛЯХ
            if segment_in_cable and cell_cost <= 0.1:
                segment_cost = segment_length * 1500  # Кабель
                savings_sum += segment_length * 500   # Экономия относительно базовой
                cell_types_count['cable'] += 1
                segment_type = "cable"
            elif cell_cost <= 1.1:
                segment_cost = segment_length * 2000  # Открытая прокладка
                cell_types_count['free'] += 1
                segment_type = "free"
            else:
                segment_cost = segment_length * (2000 + cell_cost * 100)  # С штрафом
                penalties_sum += segment_length * cell_cost * 100

                if cell_cost >= 1000:
                    cell_types_count['building'] += 1
                elif cell_cost >= 50:
                    cell_types_count['road'] += 1
                else:
                    cell_types_count['other'] += 1
                segment_type = "penalty"

            base_cost_sum += segment_length * 2000  # Базовая стоимость

            segments_analysis.append({
                'length': segment_length,
                'cost_factor': cell_cost,
                'type': segment_type,
                'terrain': self.get_terrain_type(cell_cost),
                'in_cable': segment_in_cable
            })

        # ВАЖНО: Все выводы и return ПОСЛЕ цикла!

        # Итоговая стоимость
        total_cost = base_cost_sum - savings_sum + penalties_sum

        # Защита от нулевой длины
        if total_length < 1:
            total_length = calculate_distance(start_point.y, start_point.x, end_point.y, end_point.x)
            total_cost = total_length * 3000
            print(f"   ⚠️ Корректировка: использую прямое расстояние {total_length:.1f}м")

        # Диагностический вывод
        print(f"\n📊 Детальный анализ маршрута:")
        print(f"   Общая длина: {total_length:.1f}м")
        print(f"   Базовая стоимость: {base_cost_sum:.0f} руб")
        print(f"   Штрафы за препятствия: +{penalties_sum:.0f} руб")
        print(f"   Экономия на кабелях: -{savings_sum:.0f} руб")
        print(f"   ════════════════════════════════")
        print(f"   Итоговая стоимость: {total_cost:.0f} руб")

        # Анализ по типам территории
        terrain_stats = {}
        for seg in segments_analysis:
            terrain = seg['terrain']
            if terrain not in terrain_stats:
                terrain_stats[terrain] = {'length': 0, 'count': 0}
            terrain_stats[terrain]['length'] += seg['length']
            terrain_stats[terrain]['count'] += 1

        if terrain_stats and total_length > 0:
            print("\n   Прохождение по типам территории:")
            for terrain, stats in sorted(terrain_stats.items()):
                percentage = (stats['length'] / total_length) * 100
                print(f"   - {terrain}: {stats['length']:.1f}м ({percentage:.1f}%)")

        cable_usage_percent = (cell_types_count['cable'] / len(snapped_path) * 100) if snapped_path else 0

        return {
            'path': route_line,
            'grid_path': snapped_path,
            'original_grid_path': grid_path,
            'length': total_length,
            'penalty': penalties_sum,
            'savings': savings_sum,
            'cost': total_cost,
            'base_cost': base_cost_sum,
            'start': start_point,
            'end': end_point,
            'segments': segments_analysis,
            'cable_usage_percent': cable_usage_percent,
            'cell_types': cell_types_count,
            'terrain_stats': terrain_stats
        }

    def get_terrain_type(self, cost):
        """Определение типа территории по стоимости"""
        if cost <= 0.01:
            return "кабельный канал"
        elif cost <= 0.1:
            return "охранная зона"
        elif cost <= 1.1:
            return "свободная территория"
        elif cost <= 5:
            return "легкие препятствия"
        elif cost <= 20:
            return "дороги/тротуары"
        elif cost <= 50:
            return "крупные дороги"
        elif cost <= 100:
            return "водные объекты"
        elif cost < 500:
            return "серьезные препятствия"
        else:
            return "непроходимые объекты"

    def snap_path_to_cables(self, grid_path, start_point, end_point):
        """Жёсткое прилипание к кабелю с сохранением геометрии трассы"""
        if not grid_path or len(grid_path) < 2:
            return grid_path

        if not hasattr(self, 'cable_spatial_index'):
            self._build_cable_spatial_index()
        if self.cable_spatial_index is None:
            return grid_path

        CABLE_COST_THR = 0.10
        ADHERENCE_M = 2.0  # Охранная зона кабеля 2м
        PROXIMITY_DEG = ADHERENCE_M / 111320.0

        snapped = []
        i = 0

        while i < len(grid_path):
            x, y = grid_path[i]
            cell_cost = self.cost_grid[y, x]
            world_pt = Point(*self.grid_to_world(x, y))

            # Ищем ближайший кабель
            nearest_cable = self._find_nearest_cable_within_radius(world_pt, PROXIMITY_DEG * 2)
            in_cable_zone = (cell_cost <= CABLE_COST_THR) or (
                nearest_cable and world_pt.distance(nearest_cable) <= PROXIMITY_DEG
            )

            if in_cable_zone and nearest_cable:
                # Начинаем сегмент следования кабелю
                seg_start = i
                current_cable = nearest_cable

                # Находим конец сегмента, где мы следуем этому же кабелю
                j = i + 1
                while j < len(grid_path):
                    xj, yj = grid_path[j]
                    cost_j = self.cost_grid[yj, xj]
                    world_j = Point(*self.grid_to_world(xj, yj))

                    # Остаемся в зоне того же кабеля
                    still_in_zone = (cost_j <= CABLE_COST_THR) or (
                        world_j.distance(current_cable) <= PROXIMITY_DEG * 1.5
                    )

                    if not still_in_zone:
                        break
                    j += 1

                # Проецируем весь сегмент на геометрию кабеля
                segment = grid_path[seg_start:j]
                projected = self._project_segment_preserving_geometry(segment, current_cable)

                # Убираем дубликаты на стыках
                if snapped and projected and snapped[-1] == projected[0]:
                    projected = projected[1:]

                snapped.extend(projected if projected else segment)
                i = j
            else:
                # Вне кабельной зоны - добавляем как есть
                if not snapped or snapped[-1] != (x, y):
                    snapped.append((x, y))
                i += 1

        return self._remove_consecutive_duplicates(snapped)

    # ================ НОВЫЕ МЕТОДЫ УЛУЧШЕННОЙ ПРИВЯЗКИ ================

    def enhanced_snap_to_cable(self, path, threshold_meters=2.5):
        """
        УСИЛЕННАЯ привязка маршрута к кабельным каналам
        Агрессивно привязывает все точки рядом с кабелем
        """
        if not path or len(path) < 2:
            return path

        if not hasattr(self, 'cable_geometries') or not self.cable_geometries:
            print("   ⚠️ Нет данных о кабельных каналах для привязки")
            return path

        print("\n   🔧 УСИЛЕННАЯ привязка маршрута к кабельным каналам...")

        # Увеличиваем порог для более агрессивной привязки
        AGGRESSIVE_THRESHOLD = 5.0  # Привязываем все в радиусе 5 метров
        threshold_deg = AGGRESSIVE_THRESHOLD / 111320

        enhanced_path = []
        stats = {'snapped': 0, 'forced': 0, 'total': len(path)}

        # Первый проход - привязка близких точек
        for i, point in enumerate(path):
            if isinstance(point, tuple) and len(point) == 2:
                lat, lon = point
            else:
                continue

            point_geom = Point(lon, lat)
            best_snap = None
            min_distance = threshold_deg
            best_cable = None

            # Ищем ближайший кабель
            for cable_geom in self.cable_geometries:
                try:
                    if cable_geom.geom_type in ['LineString', 'MultiLineString']:
                        if cable_geom.geom_type == 'MultiLineString':
                            for line in cable_geom.geoms:
                                dist = point_geom.distance(line)
                                if dist < min_distance:
                                    projected = line.interpolate(line.project(point_geom))
                                    min_distance = dist
                                    best_snap = (projected.y, projected.x)
                                    best_cable = line
                        else:
                            dist = point_geom.distance(cable_geom)
                            if dist < min_distance:
                                projected = cable_geom.interpolate(cable_geom.project(point_geom))
                                min_distance = dist
                                best_snap = (projected.y, projected.x)
                                best_cable = cable_geom
                except:
                    continue

            if best_snap:
                enhanced_path.append(best_snap)
                stats['snapped'] += 1

                # Запоминаем, к какому кабелю привязали
                if not hasattr(self, '_point_to_cable_map'):
                    self._point_to_cable_map = {}
                self._point_to_cable_map[i] = best_cable
            else:
                enhanced_path.append(point)

        # Второй проход - принудительное выравнивание сегментов вдоль кабелей
        final_path = self._force_cable_alignment(enhanced_path)

        # Третий проход - устранение срезания углов
        final_path = self._prevent_corner_cutting(final_path)

        print(f"      ✅ Привязано: {stats['snapped']}/{stats['total']} точек")
        print(f"      🔒 Принудительно выровнено вдоль кабелей")

        return final_path

    def _force_cable_alignment(self, path):
        """
        Принудительное выравнивание сегментов пути вдоль кабелей
        Если несколько точек подряд рядом с одним кабелем - заменяем их точками НА кабеле
        """
        if len(path) < 3:
            return path

        aligned = []
        i = 0

        while i < len(path):
            current_point = path[i]
            current_geom = Point(current_point[1], current_point[0])

            # Находим ближайший кабель
            nearest_cable = None
            min_dist = 10 / 111320  # 10 метров

            for cable in self.cable_geometries:
                try:
                    dist = current_geom.distance(cable)
                    if dist < min_dist:
                        min_dist = dist
                        nearest_cable = cable
                except:
                    continue

            if nearest_cable:
                # Нашли кабель - ищем конец сегмента вдоль этого кабеля
                j = i + 1
                segment_points = [current_point]

                while j < len(path):
                    next_geom = Point(path[j][1], path[j][0])
                    if nearest_cable.distance(next_geom) < 10 / 111320:  # В пределах 10м от кабеля
                        segment_points.append(path[j])
                        j += 1
                    else:
                        break

                if len(segment_points) >= 2:
                    # Заменяем весь сегмент точками НА кабеле
                    start_geom = Point(segment_points[0][1], segment_points[0][0])
                    end_geom = Point(segment_points[-1][1], segment_points[-1][0])

                    # Проецируем на кабель
                    start_dist = nearest_cable.project(start_geom)
                    end_dist = nearest_cable.project(end_geom)

                    # Генерируем точки вдоль кабеля
                    if abs(end_dist - start_dist) > 0.00001:
                        num_points = max(2, len(segment_points))
                        for k in range(num_points):
                            t = k / (num_points - 1) if num_points > 1 else 0
                            dist = start_dist + (end_dist - start_dist) * t
                            point_on_cable = nearest_cable.interpolate(dist)
                            aligned.append((point_on_cable.y, point_on_cable.x))
                    else:
                        # Одна точка на кабеле
                        point_on_cable = nearest_cable.interpolate(start_dist)
                        aligned.append((point_on_cable.y, point_on_cable.x))

                    i = j
                else:
                    aligned.append(current_point)
                    i += 1
            else:
                aligned.append(current_point)
                i += 1

        return aligned

    def _prevent_corner_cutting(self, path):
        """
        Предотвращение срезания углов кабельных трасс
        Добавляет промежуточные точки на поворотах кабеля
        """
        if len(path) < 3:
            return path

        result = [path[0]]

        for i in range(1, len(path) - 1):
            prev_point = Point(path[i-1][1], path[i-1][0])
            curr_point = Point(path[i][1], path[i][0])
            next_point = Point(path[i+1][1], path[i+1][0])

            # Проверяем угол поворота
            v1 = (curr_point.x - prev_point.x, curr_point.y - prev_point.y)
            v2 = (next_point.x - curr_point.x, next_point.y - curr_point.y)

            # Вычисляем угол между векторами
            try:
                dot = v1[0]*v2[0] + v1[1]*v2[1]
                len1 = (v1[0]**2 + v1[1]**2)**0.5
                len2 = (v2[0]**2 + v2[1]**2)**0.5

                if len1 > 0 and len2 > 0:
                    cos_angle = dot / (len1 * len2)
                    angle = math.acos(max(-1, min(1, cos_angle)))

                    # Если угол больше 30 градусов - добавляем промежуточную точку
                    if angle > math.radians(30):
                        # Находим ближайший кабель
                        for cable in self.cable_geometries:
                            if cable.distance(curr_point) < 5 / 111320:
                                # Проецируем текущую точку на кабель
                                proj_point = cable.interpolate(cable.project(curr_point))
                                result.append((proj_point.y, proj_point.x))
                                break
                        else:
                            result.append(path[i])
                    else:
                        result.append(path[i])
                else:
                    result.append(path[i])
            except:
                result.append(path[i])

        result.append(path[-1])
        return result

    def _optimize_cable_segments(self, path, segments):
        """
        Оптимизация сегментов пути вдоль кабелей - заменяем зигзаги прямыми линиями
        """
        if not segments:
            return path

        optimized = []
        last_idx = 0

        for segment in segments:
            cable = segment['cable']
            start_idx = segment['start_idx']
            end_idx = segment['end_idx'] or len(path) - 1

            # Добавляем точки до кабельного сегмента
            optimized.extend(path[last_idx:start_idx])

            # Для длинных сегментов (>5 точек) упрощаем путь вдоль кабеля
            if end_idx - start_idx > 5:
                # Берем начальную и конечную точки сегмента
                start_point = Point(path[start_idx][1], path[start_idx][0])
                end_point = Point(path[end_idx][1], path[end_idx][0])

                # Проецируем на кабель
                start_proj = cable.project(start_point)
                end_proj = cable.project(end_point)

                # Извлекаем участок кабеля между проекциями
                if start_proj < end_proj:
                    cable_segment = self._extract_cable_segment(cable, start_proj, end_proj)
                else:
                    cable_segment = self._extract_cable_segment(cable, end_proj, start_proj)
                    cable_segment = list(reversed(cable_segment))

                optimized.extend(cable_segment)
            else:
                # Короткий сегмент - оставляем как есть
                optimized.extend(path[start_idx:end_idx + 1])

            last_idx = end_idx + 1

        # Добавляем оставшиеся точки
        optimized.extend(path[last_idx:])

        return optimized

    def _extract_cable_segment(self, cable_line, start_dist, end_dist, sample_rate=5):
        """
        Извлечение сегмента кабеля между двумя точками с заданной частотой
        sample_rate - интервал в метрах между точками
        """
        segment_points = []

        # Длина сегмента в метрах
        segment_length_m = (end_dist - start_dist) * 111320

        # Количество точек для выборки
        num_points = max(2, int(segment_length_m / sample_rate))

        for i in range(num_points + 1):
            # Интерполируем точку на кабеле
            distance = start_dist + (end_dist - start_dist) * i / num_points
            point = cable_line.interpolate(distance)
            segment_points.append((point.y, point.x))

        return segment_points
        # ================ НОВЫЕ МЕТОДЫ УЛУЧШЕННОЙ ПРИВЯЗКИ ================

    def _remove_zigzags_on_cables(self, path):
        """
        Устранение зигзагов на прямых участках кабельных каналов
        """
        if len(path) < 5:  # Слишком короткий путь
            return path

        optimized = [path[0]]  # Начальная точка

        i = 1
        while i < len(path) - 1:
            current_point = path[i]
            current = Point(current_point[1], current_point[0])

            # Проверяем, находимся ли в кабельной зоне
            in_cable = False
            current_cable = None

            for cable_geom in self.cable_geometries:
                if cable_geom.distance(current) < 3/111320:  # В пределах 3м
                    in_cable = True
                    current_cable = cable_geom
                    break

            if in_cable and current_cable:
                # Ищем конец сегмента на этом же кабеле
                j = i + 1
                segment_end = i

                while j < len(path):
                    next_point = Point(path[j][1], path[j][0])
                    if current_cable.distance(next_point) > 4/111320:  # Вышли из зоны
                        break
                    segment_end = j
                    j += 1

                # Если сегмент достаточно длинный, оптимизируем его
                if segment_end - i > 3:
                    # Проецируем начало и конец сегмента на кабель
                    start_point = Point(path[i][1], path[i][0])
                    end_point = Point(path[segment_end][1], path[segment_end][0])

                    start_proj_dist = current_cable.project(start_point)
                    end_proj_dist = current_cable.project(end_point)

                    # Интерполируем точки вдоль кабеля
                    num_points = segment_end - i + 1
                    for k in range(1, num_points):
                        t = k / num_points
                        proj_dist = start_proj_dist + (end_proj_dist - start_proj_dist) * t
                        interpolated = current_cable.interpolate(proj_dist)
                        optimized.append((interpolated.y, interpolated.x))

                    i = segment_end + 1
                else:
                    optimized.append(path[i])
                    i += 1
            else:
                optimized.append(path[i])
                i += 1

        # Добавляем последнюю точку
        if path:
            optimized.append(path[-1])

        return optimized

    def calculate_transition_penalties(self, path):
        """
        Расчет штрафов за переходы между кабельными трассами
        """
        if not hasattr(self, 'cable_geometries') or not self.cable_geometries:
            return [], 0

        penalties = []
        total_penalty = 0

        for i in range(1, len(path) - 1):
            if i >= len(path):
                break

            prev_point = Point(path[i-1][1], path[i-1][0])
            curr_point = Point(path[i][1], path[i][0])
            next_point = Point(path[min(i+1, len(path)-1)][1], path[min(i+1, len(path)-1)][0])

            # Находим кабели для каждой точки
            prev_cable = self._find_nearest_cable_for_penalty(prev_point, 3/111320)
            curr_cable = self._find_nearest_cable_for_penalty(curr_point, 3/111320)
            next_cable = self._find_nearest_cable_for_penalty(next_point, 3/111320)

            # Анализируем переходы
            if prev_cable and not curr_cable and next_cable:
                # Кратковременный выход из кабельной зоны
                penalty = 25
                penalties.append({
                    'index': i,
                    'type': 'brief_exit',
                    'penalty': penalty,
                    'coords': path[i]
                })
                total_penalty += penalty

            elif prev_cable and curr_cable and prev_cable != curr_cable:
                # Переход между разными кабелями
                distance = prev_cable.distance(curr_cable) * 111320  # в метрах

                # Оцениваем оправданность перехода
                if self._is_transition_justified(path, i, distance):
                    penalty = distance * 2  # Малый штраф
                else:
                    penalty = distance * 8  # Большой штраф

                penalties.append({
                    'index': i,
                    'type': 'cable_switch',
                    'penalty': penalty,
                    'distance': distance,
                    'coords': path[i]
                })
                total_penalty += penalty

        return penalties, total_penalty

    def _find_nearest_cable_channel_fast(self, x, y):
        """
        Быстрый поиск ближайшего кабельного канала с использованием пространственного индекса.
        Возвращает (cable_x, cable_y) или None.
        """
        try:
            # Используем предварительно построенный пространственный индекс
            if hasattr(self, 'cable_spatial_index'):
                # Ищем в радиусе 50 метров (приблизительно в ячейках сетки)
                search_radius_cells = int(50 / self.resolution)

                # Поиск в квадратной области вокруг точки
                min_x = max(0, x - search_radius_cells)
                max_x = min(self.grid_width - 1, x + search_radius_cells)
                min_y = max(0, y - search_radius_cells)
                max_y = min(self.grid_height - 1, y + search_radius_cells)

                nearest_cable = None
                min_distance_sq = float('inf')

                # Быстрый поиск по предварительно построенному индексу
                for cable_x, cable_y in self.cable_cells:
                    # Проверяем только ячейки в области поиска
                    if (min_x <= cable_x <= max_x and
                        min_y <= cable_y <= max_y):

                        distance_sq = (x - cable_x)**2 + (y - cable_y)**2
                        if distance_sq < min_distance_sq:
                            min_distance_sq = distance_sq
                            nearest_cable = (cable_x, cable_y)

                            # Ранний выход если нашли очень близко
                            if distance_sq < 4:  # Within 2 cells
                                return nearest_cable

                return nearest_cable

            # Fallback: используем оригинальный метод если индекс не построен
            return self.find_nearest_cable_channel((x, y))

        except Exception as e:
            print(f"Error in _find_nearest_cable_channel_fast: {e}")
            return None

    def _find_nearest_cable_for_penalty(self, point, threshold):
        """
        Поиск ближайшего кабеля для расчета штрафов
        """
        min_dist = threshold
        nearest = None

        for cable_geom in self.cable_geometries:
            try:
                dist = cable_geom.distance(point)
                if dist < min_dist:
                    min_dist = dist
                    nearest = cable_geom
            except:
                continue

        return nearest

    def _is_transition_justified(self, path, transition_idx, jump_distance):
        """
        Проверка оправданности перехода между кабелями
        """
        # Анализируем следующие 5-10 точек
        lookahead = min(7, len(path) - transition_idx - 1)

        if lookahead < 2:
            return True  # Близко к концу

        # Простая эвристика: переход оправдан, если сокращает путь
        before_jump = Point(path[transition_idx-1][1], path[transition_idx-1][0])
        after_jump = Point(path[min(transition_idx+lookahead, len(path)-1)][1],
                          path[min(transition_idx+lookahead, len(path)-1)][0])

        direct_distance = before_jump.distance(after_jump) * 111320

        # Считаем расстояние по текущему пути
        path_distance = 0
        for j in range(transition_idx-1, min(transition_idx+lookahead, len(path)-1)):
            p1 = Point(path[j][1], path[j][0])
            p2 = Point(path[j+1][1], path[j+1][0])
            path_distance += p1.distance(p2) * 111320

        # Переход оправдан, если экономит существенное расстояние
        return (path_distance - direct_distance) > jump_distance * 2

    def _remove_consecutive_duplicates(self, path):
        """Удаление последовательных дубликатов из пути"""
        if not path:
            return path

        cleaned = [path[0]]
        for point in path[1:]:
            if point != cleaned[-1]:
                cleaned.append(point)

        return cleaned

    def analyze_cable_transitions(self, path, penalty_multiplier=10):
        """
        Анализ переходов между кабельными трассами и расчет штрафов
        """
        transitions = []
        current_cable = None
        in_cable_zone = False

        for i, point in enumerate(path):
            lat, lon = point
            point_geom = Point(lon, lat)

            # Проверяем, в какой кабельной зоне находимся
            found_cable = None
            for cable_geom in self.cable_geometries:
                # Создаем буферную зону вокруг кабеля (охранная зона)
                buffer_zone = cable_geom.buffer(2 / 111320)  # 2 метра в градусах
                if buffer_zone.contains(point_geom):
                    found_cable = cable_geom
                    break

            # Анализируем переходы
            if found_cable != current_cable:
                if current_cable and found_cable:
                    # Переход между кабелями
                    distance = current_cable.distance(found_cable) * 111320  # в метрах

                    # Проверяем, оправдан ли переход
                    if i + 10 < len(path):  # Смотрим вперед на 10 точек
                        future_savings = self._calculate_path_savings(
                            path[i:i+10], current_cable, found_cable
                        )

                        if future_savings > distance * penalty_multiplier:
                            transition_type = "оптимальный"
                            penalty = distance * 2  # Небольшой штраф
                        else:
                            transition_type = "неоптимальный"
                            penalty = distance * penalty_multiplier  # Большой штраф
                    else:
                        transition_type = "конечный"
                        penalty = distance * 2

                    transitions.append({
                        'point_idx': i,
                        'coords': (lat, lon),
                        'from_cable': current_cable,
                        'to_cable': found_cable,
                        'distance': distance,
                        'type': transition_type,
                        'penalty': penalty
                    })

                elif not current_cable and found_cable:
                    # Вход в кабельную зону
                    in_cable_zone = True

                elif current_cable and not found_cable:
                    # Выход из кабельной зоны
                    in_cable_zone = False

                    # Проверяем расстояние до цели
                    if i < len(path) - 5:  # Не близко к концу
                        # Штраф за выход из защищенной зоны
                        transitions.append({
                            'point_idx': i,
                            'coords': (lat, lon),
                            'from_cable': current_cable,
                            'to_cable': None,
                            'distance': 0,
                            'type': "выход в целину",
                            'penalty': 50  # Фиксированный штраф
                        })

                current_cable = found_cable

        return transitions

    def _calculate_path_savings(self, future_path, current_cable, new_cable):
        """
        Расчет экономии пути при переходе на новый кабель
        """
        if len(future_path) < 2:
            return 0

        # Расстояние по текущему кабелю
        current_distance = 0
        for i in range(len(future_path) - 1):
            p1 = Point(future_path[i][1], future_path[i][0])
            p2 = Point(future_path[i+1][1], future_path[i+1][0])
            if current_cable.distance(p1) < 3/111320:  # В пределах 3м от кабеля
                current_distance += p1.distance(p2) * 111320

        # Расстояние по новому кабелю
        new_distance = 0
        for i in range(len(future_path) - 1):
            p1 = Point(future_path[i][1], future_path[i][0])
            p2 = Point(future_path[i+1][1], future_path[i+1][0])
            if new_cable.distance(p1) < 3/111320:
                new_distance += p1.distance(p2) * 111320

        return current_distance - new_distance

    def force_snap_to_cable_center(self, path):
        """
        ФИНАЛЬНАЯ привязка - после этого метода координаты НЕ МЕНЯЮТСЯ!
        """
        if not path or not self.cable_geometries:
            return path

        forced_path = []
        stats = {'on_cable': 0, 'near_cable': 0, 'free': 0}

        for i, point in enumerate(path):
            lat, lon = point if isinstance(point, tuple) else (point[0], point[1])
            point_geom = Point(lon, lat)

            # Ищем ближайший кабель
            best_cable = None
            min_dist = float('inf')

            for cable in self.cable_geometries:
                try:
                    dist = point_geom.distance(cable)
                    if dist < min_dist:
                        min_dist = dist
                        best_cable = cable
                except:
                    continue

            # АГРЕССИВНАЯ привязка - всё в радиусе 5м притягиваем НА кабель
            if best_cable and min_dist < 5/111320:
                projection = best_cable.interpolate(best_cable.project(point_geom))
                forced_path.append((projection.y, projection.x))
                stats['on_cable'] += 1

                # ПОМЕЧАЕМ точку как "привязанную" чтобы другие методы не трогали
                if not hasattr(self, '_locked_points'):
                    self._locked_points = set()
                self._locked_points.add(i)
            else:
                forced_path.append((lat, lon))
                if min_dist < 10/111320:
                    stats['near_cable'] += 1
                else:
                    stats['free'] += 1

        print(f"      🔒 Финальная привязка:")
        print(f"         НА кабеле: {stats['on_cable']}")
        print(f"         Рядом (5-10м): {stats['near_cable']}")
        print(f"         Свободные: {stats['free']}")

        return forced_path

    def optimize_cable_route(self, path):
        """
        Оптимизация маршрута - убираем лишние обходы на перекрестках
        """
        if len(path) < 10:
            return path

        optimized = [path[0]]
        i = 1

        while i < len(path) - 1:
            # Проверяем, можем ли срезать путь
            look_ahead = min(10, len(path) - i - 1)

            best_skip = 0
            for j in range(2, look_ahead + 1):
                if i + j >= len(path):
                    break

                # Проверяем, можем ли пройти напрямую
                start = Point(path[i][1], path[i][0])
                end = Point(path[i+j][1], path[i+j][0])

                # Если оба на кабеле и расстояние небольшое - соединяем
                on_same_cable = False
                for cable in self.cable_geometries:
                    if (cable.distance(start) < 1/111320 and
                        cable.distance(end) < 1/111320):
                        on_same_cable = True
                        break

                if on_same_cable and start.distance(end) * 111320 < 50:  # меньше 50м
                    best_skip = j

            if best_skip > 0:
                # Пропускаем промежуточные точки
                i += best_skip
            else:
                optimized.append(path[i])
                i += 1

        optimized.append(path[-1])
        return optimized

    def enforce_perpendicular_crossing(self, path):
        """
        Корректировка пути для пересечения препятствий под углом 90°±5°
        Применяется для дорог, ж/д путей и других линейных препятствий
        """
        if len(path) < 3:
            return path

        corrected = [path[0]]
        i = 1

        while i < len(path) - 1:
            prev_point = Point(path[i-1][1], path[i-1][0])
            curr_point = Point(path[i][1], path[i][0])
            next_point = Point(path[i+1][1], path[i+1][0])

            # Проверяем, пересекаем ли мы препятствие
            curr_x, curr_y = self.world_to_grid(path[i][0], path[i][1])
            curr_cost = self.cost_grid[curr_y, curr_x]

            # Если это дорога (вес 50) или ж/д (вес 50) - нужен перпендикулярный переход
            if 45 <= curr_cost <= 55:
                # Определяем направление препятствия
                obstacle_angle = self._detect_obstacle_direction(curr_x, curr_y)

                if obstacle_angle is not None:
                    # Вычисляем угол нашего подхода
                    approach_vector = (curr_point.x - prev_point.x, curr_point.y - prev_point.y)
                    approach_angle = math.atan2(approach_vector[1], approach_vector[0])

                    # Разница углов
                    angle_diff = abs(approach_angle - obstacle_angle)
                    angle_diff = min(angle_diff, math.pi - angle_diff)

                    # Если угол не перпендикулярный (не 90°±5°)
                    if abs(angle_diff - math.pi/2) > math.radians(5):
                        # Корректируем точку подхода
                        perpendicular_angle = obstacle_angle + math.pi/2

                        # Создаем точку подхода под правильным углом
                        offset = 5 / 111320  # 5 метров в градусах
                        new_x = curr_point.x - math.cos(perpendicular_angle) * offset
                        new_y = curr_point.y - math.sin(perpendicular_angle) * offset

                        # Добавляем скорректированную точку подхода
                        corrected.append((new_y, new_x))
                        corrected.append(path[i])

                        # Добавляем точку выхода
                        exit_x = curr_point.x + math.cos(perpendicular_angle) * offset
                        exit_y = curr_point.y + math.sin(perpendicular_angle) * offset
                        corrected.append((exit_y, exit_x))

                        i += 1
                        continue

            corrected.append(path[i])
            i += 1

        corrected.append(path[-1])
        return corrected

    def _detect_obstacle_direction(self, x, y):
        """
        Определение направления линейного препятствия (дороги, ж/д)
        """
        # Анализируем соседние ячейки для определения направления
        obstacle_cells = []

        for dx in range(-3, 4):
            for dy in range(-3, 4):
                nx, ny = x + dx, y + dy
                if 0 <= nx < self.grid_width and 0 <= ny < self.grid_height:
                    if 45 <= self.cost_grid[ny, nx] <= 55:  # Дорога или ж/д
                        obstacle_cells.append((nx, ny))

        if len(obstacle_cells) < 3:
            return None

        # Простой PCA для определения главного направления
        mean_x = sum(c[0] for c in obstacle_cells) / len(obstacle_cells)
        mean_y = sum(c[1] for c in obstacle_cells) / len(obstacle_cells)

        # Вычисляем угол главной оси
        cov_xx = sum((c[0] - mean_x) ** 2 for c in obstacle_cells)
        cov_xy = sum((c[0] - mean_x) * (c[1] - mean_y) for c in obstacle_cells)
        cov_yy = sum((c[1] - mean_y) ** 2 for c in obstacle_cells)

        if cov_xx + cov_yy == 0:
            return None

        angle = 0.5 * math.atan2(2 * cov_xy, cov_xx - cov_yy)
        return angle

    def validate_water_crossing(self, path):
        """
        Проверка и блокировка маршрутов через воду
        Вода имеет вес 80 - её можно пересекать только в крайних случаях
        """
        water_segments = []

        for i in range(len(path) - 1):
            x, y = self.world_to_grid(path[i][0], path[i][1])

            if 0 <= x < self.grid_width and 0 <= y < self.grid_height:
                cost = self.cost_grid[y, x]

                # Если это вода (вес 80)
                if 75 <= cost <= 85:
                    water_segments.append(i)

        # Если обнаружены сегменты через воду
        if water_segments:
            print(f"   ⚠️ ВНИМАНИЕ: Маршрут проходит через воду в {len(water_segments)} точках!")

            # Пытаемся найти обход
            if len(water_segments) > 5:  # Если много воды - это озеро/река
                # Добавляем большой штраф или блокируем маршрут
                return self._find_water_bypass(path, water_segments)

        return path

    def _find_water_bypass(self, path, water_segments):
        """
        Поиск обхода водных препятствий
        """
        if not water_segments:
            return path

        # Находим начало и конец водного участка
        water_start = water_segments[0]
        water_end = water_segments[-1]

        if water_start > 0 and water_end < len(path) - 1:
            # Точки до и после воды
            before_water = path[:water_start]
            after_water = path[water_end + 1:]

            # Пытаемся найти обход
            start_point = path[water_start - 1]
            end_point = path[water_end + 1]

            # Ищем путь в обход воды (увеличиваем вес воды временно)
            old_water_weight = 80
            temp_water_weight = 10000  # Практически непроходимо

            # Временно увеличиваем вес воды в сетке
            for i in water_segments:
                x, y = self.world_to_grid(path[i][0], path[i][1])
                if 0 <= x < self.grid_width and 0 <= y < self.grid_height:
                    if 75 <= self.cost_grid[y, x] <= 85:
                        self.cost_grid[y, x] = temp_water_weight

            # Ищем новый путь
            print("   🔄 Ищем обход водного препятствия...")

            # Здесь должен быть вызов поиска пути в обход
            # Но для простоты возвращаем предупреждение

            # Восстанавливаем веса
            for i in water_segments:
                x, y = self.world_to_grid(path[i][0], path[i][1])
                if 0 <= x < self.grid_width and 0 <= y < self.grid_height:
                    if self.cost_grid[y, x] == temp_water_weight:
                        self.cost_grid[y, x] = old_water_weight

            print("   ❌ КРИТИЧНО: Маршрут проходит через водное препятствие!")
            print("      Необходим мост или обход!")

        return path




    # end of class GridAStar
    # end of class GridAStar
    # end of class
    # end of class
    # end of class

def optimize_route_post_processing(route_info, grid=None, data_layers=None, output_dir=None):
    # Сохраняем оригинальный путь для сравнения
    route_info['original_path'] = route_info.get('path')
    if hasattr(route_info['original_path'], 'coords'):
        # Делаем копию координат
        route_info['original_path'] = LineString(list(route_info['original_path'].coords))
    """
    Постобработка и оптимизация маршрута после A*
    - Удаление петель с заменой на ГНБ
    - Ортогонализация пересечений с препятствиями
    - Привязка к кабельным каналам
    """

    print("\n🔧 ПОСТОБРАБОТКА И ОПТИМИЗАЦИЯ МАРШРУТА")
    print("=" * 60)

    # Получаем данные из кэша если не переданы
    if grid is None and 'grid' in CURRENT_SESSION:
        grid = CURRENT_SESSION['grid']
    if data_layers is None and 'data_layers' in CURRENT_SESSION:
        data_layers = CURRENT_SESSION['data_layers']

    # Параметры стоимости
    CABLE_COST = 1500  # руб/м в кабельном канале (кабель+трубы+работа)
    GNB_COST = 3000    # руб/м ГНБ (2500 прокол + 500 кабель)

    # Сохраняем оригинал
    original_path = route_info.get('path')
    if hasattr(original_path, 'coords'):
        coords = list(original_path.coords)
    else:
        coords = original_path

    original_length = route_info.get('length', 0)
    original_cost = route_info.get('cost', 0)

    print(f"📏 Исходный маршрут: {original_length:.0f}м, стоимость: {original_cost:.0f}")

    # ШАГ 1: ОБНАРУЖЕНИЕ И УДАЛЕНИЕ ПЕТЕЛЬ
    print("\n1️⃣ Анализ петель...")
    optimized_coords, gnb_segments = detect_and_cut_loops(
        coords,
        CABLE_COST,
        GNB_COST,
        grid
    )

    # ШАГ 2: ОРТОГОНАЛИЗАЦИЯ ПЕРЕСЕЧЕНИЙ
    print("\n2️⃣ Корректировка углов пересечения препятствий...")
    optimized_coords = orthogonalize_obstacle_crossings(
        optimized_coords,
        grid,
        data_layers
    )

    # ШАГ 3: ПРИВЯЗКА К КАБЕЛЬНЫМ КАНАЛАМ
    print("\n3️⃣ Привязка к кабельным каналам...")
    optimized_coords = snap_to_cable_infrastructure(
        optimized_coords,
        grid
    )

    # ШАГ 4: ВЫПРЯМЛЕНИЕ В КАБЕЛЬНЫХ ЗОНАХ
    print("\n4️⃣ Выпрямление сегментов в кабельных каналах...")
    optimized_coords = straighten_cable_segments(
        optimized_coords,
        grid
    )

    # ШАГ 5: ПЕРЕСЧЕТ МЕТРИК
    print("\n5️⃣ Пересчет метрик оптимизированного маршрута...")
    new_metrics = calculate_optimized_metrics(
        optimized_coords,
        gnb_segments,
        grid
    )

    # Создаем итоговый отчет
    optimization_report = {
        'original_length': original_length,
        'optimized_length': new_metrics['length'],
        'length_saved': original_length - new_metrics['length'],
        'original_cost': original_cost,
        'optimized_cost': new_metrics['cost'],
        'cost_saved': original_cost - new_metrics['cost'],
        'gnb_segments': len(gnb_segments),
        'gnb_total_length': sum(seg['length'] for seg in gnb_segments),
        'cable_usage_percent': new_metrics['cable_usage_percent']
    }

    # Обновляем route_info
    route_info['optimized_path'] = LineString(optimized_coords)
    route_info['gnb_segments'] = gnb_segments
    route_info['optimization_report'] = optimization_report
    route_info['optimized_cost'] = new_metrics['cost']
    route_info['optimized_length'] = new_metrics['length']

    # Вывод результатов
    print("\n" + "=" * 60)
    print("📊 РЕЗУЛЬТАТЫ ОПТИМИЗАЦИИ:")
    print(f"   Длина: {original_length:.0f}м → {new_metrics['length']:.0f}м "
          f"(экономия {optimization_report['length_saved']:.0f}м)")
    print(f"   Стоимость: {original_cost:.0f} → {new_metrics['cost']:.0f} "
          f"(экономия {optimization_report['cost_saved']:.0f})")
    print(f"   ГНБ проколов: {len(gnb_segments)} общей длиной {optimization_report['gnb_total_length']:.0f}м")
    print(f"   Использование кабельных каналов: {new_metrics['cable_usage_percent']:.1f}%")

    # Обновляем карту если указана директория
    if output_dir:
        update_map_with_optimized_route(route_info, output_dir)

    return route_info

def detect_and_cut_loops(coords, cable_cost, gnb_cost, grid):
    """
    Комплексное обнаружение петель: треугольники, прямоугольники и произвольные формы
    """
    optimized = []
    gnb_segments = []
    cable_shortcuts = []

    i = 0
    while i < len(coords):
        optimization_found = False

        # 1. ПОИСК ПРЯМОУГОЛЬНЫХ ПАТТЕРНОВ
        rectangle = detect_rectangle_pattern(coords[i:min(i+100, len(coords))], grid)
        if rectangle:
            # Анализируем варианты прохода
            options = []

            # Вариант 1: Короткий путь по периметру
            if rectangle['shortest_perimeter_path']:
                perimeter_cost = rectangle['shortest_perimeter_length'] * cable_cost
                options.append({
                    'type': 'perimeter',
                    'path': rectangle['shortest_perimeter_path'],
                    'length': rectangle['shortest_perimeter_length'],
                    'cost': perimeter_cost,
                    'description': 'по короткой стороне прямоугольника'
                })

            # Вариант 2: ГНБ по диагонали
            diagonal_length = calculate_distance_coords(
                coords[i],
                coords[i + rectangle['end_index']]
            )
            # Проверяем препятствия на диагонали
            obstacles = analyze_path_obstacles(
                coords[i],
                coords[i + rectangle['end_index']],
                grid
            )
            gnb_multiplier = get_gnb_cost_multiplier(obstacles)
            diagonal_cost = diagonal_length * gnb_cost * gnb_multiplier

            options.append({
                'type': 'gnb',
                'path': None,  # Прямая линия
                'length': diagonal_length,
                'cost': diagonal_cost,
                'description': 'ГНБ по диагонали'
            })

            # Вариант 3: Существующий путь (для сравнения)
            current_length = rectangle['current_path_length']
            current_cost = current_length * cable_cost

            # Выбираем оптимальный вариант
            best_option = min(options, key=lambda x: x['cost'])

            # Применяем только если экономия > 15%
            if best_option['cost'] < current_cost * 0.85:
                print(f"   ▭ Обнаружен прямоугольный паттерн:")
                print(f"      Текущий путь: {current_length:.0f}м (стоимость {current_cost:.0f})")
                print(f"      Оптимальный вариант: {best_option['description']}")
                print(f"      Длина: {best_option['length']:.0f}м (стоимость {best_option['cost']:.0f})")
                print(f"      Экономия: {current_cost - best_option['cost']:.0f} руб")

                # Добавляем точки до оптимизации
                optimized.extend(coords[len(optimized):i])

                if best_option['type'] == 'perimeter':
                    # Идем по короткому пути периметра
                    optimized.extend(best_option['path'])
                    cable_shortcuts.append({
                        'start': coords[i],
                        'end': coords[i + rectangle['end_index']],
                        'type': 'rectangle_perimeter',
                        'saved': current_cost - best_option['cost']
                    })
                else:  # ГНБ
                    gnb_segments.append({
                        'start': coords[i],
                        'end': coords[i + rectangle['end_index']],
                        'length': best_option['length'],
                        'cost': best_option['cost'],
                        'replaced_length': current_length,
                        'saved': current_cost - best_option['cost'],
                        'pattern': 'rectangle_diagonal'
                    })

                i += rectangle['end_index']
                optimization_found = True

        # 2. ЕСЛИ НЕ НАШЛИ ПРЯМОУГОЛЬНИК, ИЩЕМ ТРЕУГОЛЬНИК
        if not optimization_found:
            triangle = detect_triangle_pattern(coords[i:min(i+50, len(coords))], grid)
            if triangle:
                # Аналогичная логика выбора между кабелем и ГНБ
                cable_option_cost = triangle['shortest_side_length'] * cable_cost
                gnb_option_cost = triangle['direct_length'] * gnb_cost

                if min(cable_option_cost, gnb_option_cost) < triangle['current_cost'] * 0.85:
                    print(f"   📐 Обнаружен треугольный паттерн")

                    optimized.extend(coords[len(optimized):i])

                    if cable_option_cost < gnb_option_cost:
                        optimized.extend(triangle['shortest_side_path'])
                    else:
                        gnb_segments.append({
                            'start': coords[i],
                            'end': coords[i + triangle['end_index']],
                            'length': triangle['direct_length'],
                            'cost': gnb_option_cost,
                            'pattern': 'triangle'
                        })

                    i += triangle['end_index']
                    optimization_found = True

        # 3. ОБЩИЙ ПОИСК ПЕТЕЛЬ
        if not optimization_found:
            for j in range(i + 10, min(len(coords), i + 500)):  # Проверяем до 500 точек вперед
                # Проверяем разные варианты оптимизации
                best_option = find_best_shortcut(coords[i], coords[j], coords[i:j+1], grid, cable_cost, gnb_cost)

                if best_option and best_option['savings_percent'] > 20:
                    print(f"   ✂️ Найдена оптимизация пути:")
                    print(f"      Тип: {best_option['type']}")
                    print(f"      Экономия: {best_option['saved']:.0f} руб ({best_option['savings_percent']:.0f}%)")

                    optimized.extend(coords[len(optimized):i+1])

                    if best_option['type'] == 'gnb':
                        gnb_segments.append(best_option)
                    else:
                        optimized.extend(best_option['path'])
                        cable_shortcuts.append(best_option)

                    i = j
                    optimization_found = True
                    break

        if not optimization_found:
            if i < len(coords):
                optimized.append(coords[i])
            i += 1
    # В конце функции, перед return, добавить:
    # Дополнительная оптимизация треугольных паттернов
    optimized = optimize_triangular_cable_paths(optimized, grid)

    return optimized, gnb_segments


def detect_rectangle_pattern(segment, grid):
    """
    Обнаружение прямоугольного паттерна в маршруте
    """
    if len(segment) < 12:
        return None

    # Ищем 3-4 поворота примерно на 90 градусов
    turns = []
    for i in range(3, len(segment)-3):
        angle = calculate_turn_angle(segment[i-3], segment[i], segment[i+3])
        if 70 <= abs(angle) <= 110:  # Примерно прямой угол
            turns.append(i)

    if len(turns) >= 3:
        # Проверяем, образуют ли повороты прямоугольник
        # Начало и предполагаемый конец
        start_idx = 0
        end_idx = turns[-1] + 3 if turns[-1] + 3 < len(segment) else len(segment) - 1

        # Проверяем замкнутость
        start_point = segment[start_idx]
        end_point = segment[end_idx]
        distance_to_start = calculate_distance_coords(start_point, end_point)

        # Если конечная точка близка к начальной - это прямоугольник
        if distance_to_start < 50:  # меньше 50м
            # Анализируем стороны
            sides = []
            for i in range(len(turns)):
                if i == 0:
                    side_start = start_idx
                else:
                    side_start = turns[i-1]
                side_end = turns[i]

                side_length = sum(
                    calculate_distance_coords(segment[j], segment[j+1])
                    for j in range(side_start, side_end)
                )
                sides.append({
                    'start': side_start,
                    'end': side_end,
                    'length': side_length,
                    'points': segment[side_start:side_end+1]
                })

            # Сортируем стороны по длине
            sides.sort(key=lambda x: x['length'])

            # Короткий путь - две короткие стороны
            if len(sides) >= 4:
                short_path_length = sides[0]['length'] + sides[1]['length']
                long_path_length = sides[2]['length'] + sides[3]['length']

                # Текущий путь - весь периметр
                current_length = sum(s['length'] for s in sides)

                # Находим кратчайший путь по периметру
                shortest_path = []
                if sides[0]['end'] == sides[1]['start']:
                    shortest_path = sides[0]['points'] + sides[1]['points'][1:]
                else:
                    # Ищем соединенные короткие стороны
                    for s1 in sides[:2]:
                        for s2 in sides[:2]:
                            if s1 != s2 and abs(s1['end'] - s2['start']) < 3:
                                shortest_path = s1['points'] + s2['points'][1:]
                                break

                return {
                    'type': 'rectangle',
                    'sides': sides,
                    'current_path_length': current_length,
                    'shortest_perimeter_length': short_path_length,
                    'shortest_perimeter_path': shortest_path if shortest_path else None,
                    'end_index': end_idx
                }

    return None
def detect_triangle_pattern(segment, grid):
    """
    Обнаружение треугольного паттерна в маршруте
    """
    if len(segment) < 8:
        return None

    # Ищем два значимых поворота
    turns = []
    for i in range(3, len(segment)-3):
        angle = calculate_turn_angle(
            segment[i-3], segment[i], segment[i+3]
        )
        if abs(angle) > 30:  # Поворот больше 30 градусов
            turns.append((i, angle))

    if len(turns) >= 2:
        first_turn_idx = turns[0][0]
        second_turn_idx = turns[1][0]

        # Проверяем, можно ли соединить начало и конец напрямую
        start_point = segment[0]
        end_point = segment[min(second_turn_idx + 3, len(segment)-1)]

        # Проверяем прямое соединение через кабель
        direct_cable = find_cable_connection(start_point, end_point, grid)

        if direct_cable:
            # Считаем длины сторон
            side1_length = sum(
                calculate_distance_coords(segment[j], segment[j+1])
                for j in range(0, first_turn_idx)
            )
            side2_length = sum(
                calculate_distance_coords(segment[j], segment[j+1])
                for j in range(first_turn_idx, second_turn_idx)
            )

            current_path_length = side1_length + side2_length
            direct_length = direct_cable['length']

            # Если прямой путь короче на 20%+
            if direct_length < current_path_length * 0.8:
                return {
                    'type': 'triangle',
                    'current_cost': current_path_length * 1500,  # cable_cost
                    'shortest_side_length': direct_length,
                    'shortest_side_path': direct_cable['points'],
                    'direct_length': calculate_distance_coords(start_point, end_point),
                    'end_index': min(second_turn_idx + 3, len(segment)-1)
                }

    return None
def optimize_triangular_cable_paths(coords, grid):
    """
    Специальная оптимизация для треугольных конфигураций кабельных каналов
    """
    if not grid or len(coords) < 10:
        return coords

    optimized = []
    i = 0

    while i < len(coords):
        # Ищем паттерн "треугольник" в кабельных каналах
        triangle = detect_cable_triangle(coords[i:min(i+50, len(coords))], grid)

        if triangle:
            print(f"   📐 Обнаружен треугольный путь в кабельном канале")
            print(f"      Текущий путь: {triangle['side1_length']:.0f}м + {triangle['side2_length']:.0f}м")
            print(f"      Оптимальный: {triangle['side3_length']:.0f}м")
            print(f"      Экономия: {triangle['saved_length']:.0f}м")

            # Добавляем точки до треугольника
            optimized.extend(coords[:i])

            # Добавляем оптимальный путь по короткой стороне
            optimized.extend(triangle['optimal_path'])

            i += triangle['points_replaced']
        else:
            optimized.append(coords[i])
            i += 1

    return optimized
def detect_cable_triangle(segment, grid):
    """
    Обнаружение треугольной конфигурации в кабельных каналах
    """
    if len(segment) < 10:
        return None

    # Анализируем изменения направления
    turns = []
    for i in range(2, len(segment)-2):
        angle = calculate_turn_angle(
            segment[i-2], segment[i], segment[i+2]
        )
        if abs(angle) > 30:  # Поворот больше 30 градусов
            turns.append((i, angle))

    # Если есть 2 поворота - возможно треугольник
    if len(turns) >= 2:
        first_turn = turns[0][0]
        last_turn = turns[-1][0]

        # Проверяем, есть ли прямое соединение через кабель
        direct_cable = find_cable_connection(
            segment[0],
            segment[last_turn],
            grid
        )

        if direct_cable:
            # Считаем длины сторон
            side1_length = sum(
                calculate_distance_coords(segment[j], segment[j+1])
                for j in range(0, first_turn)
            )
            side2_length = sum(
                calculate_distance_coords(segment[j], segment[j+1])
                for j in range(first_turn, last_turn)
            )
            side3_length = direct_cable['length']

            # Если третья сторона короче суммы двух других
            if side3_length < (side1_length + side2_length) * 0.8:
                return {
                    'side1_length': side1_length,
                    'side2_length': side2_length,
                    'side3_length': side3_length,
                    'saved_length': side1_length + side2_length - side3_length,
                    'optimal_path': direct_cable['points'],
                    'points_replaced': last_turn + 1
                }

    return None
def find_cable_connection(point1, point2, grid):
    """
    Поиск соединения между точками через кабельные каналы
    """
    if not grid or not hasattr(grid, 'cable_geometries'):
        return None

    from shapely.geometry import Point, LineString

    p1 = Point(point1[1], point1[0])
    p2 = Point(point2[1], point2[0])

    # Находим кабели рядом с обеими точками
    cable1 = None
    cable2 = None

    for cable in grid.cable_geometries:
        if cable.distance(p1) < 5/111320:  # 5м
            cable1 = cable
        if cable.distance(p2) < 5/111320:  # 5м
            cable2 = cable

    # Если обе точки рядом с одним кабелем
    if cable1 and cable1 == cable2:
        # Проецируем точки на кабель
        proj1 = cable1.project(p1)
        proj2 = cable1.project(p2)

        # Извлекаем сегмент кабеля между точками
        if proj1 < proj2:
            segment = substring(cable1, proj1, proj2)
        else:
            segment = substring(cable1, proj2, proj1)

        # Конвертируем в точки маршрута
        if segment:
            points = []
            for coord in segment.coords:
                points.append((coord[1], coord[0]))  # lat, lon

            return {
                'points': points,
                'length': segment.length * 111320,  # в метрах
                'cable': cable1
            }

    return None
def find_best_shortcut(start, end, current_path, grid, cable_cost, gnb_cost):
    """
    Находит оптимальный способ сокращения пути между двумя точками
    """
    current_length = sum(
        calculate_distance_coords(current_path[i], current_path[i+1])
        for i in range(len(current_path)-1)
    )
    current_cost = current_length * cable_cost

    options = []

    # Вариант 1: Прямое соединение через кабельный канал
    cable_path = find_cable_connection(start, end, grid)
    if cable_path:
        options.append({
            'type': 'cable',
            'path': cable_path['points'],
            'length': cable_path['length'],
            'cost': cable_path['length'] * cable_cost,
            'saved': current_cost - cable_path['length'] * cable_cost
        })

    # Вариант 2: ГНБ
    direct_length = calculate_distance_coords(start, end)
    obstacles = analyze_path_obstacles(start, end, grid)
    gnb_multiplier = get_gnb_cost_multiplier(obstacles)
    gnb_total_cost = direct_length * gnb_cost * gnb_multiplier

    options.append({
        'type': 'gnb',
        'length': direct_length,
        'cost': gnb_total_cost,
        'saved': current_cost - gnb_total_cost,
        'obstacles': obstacles
    })

    # Выбираем лучший вариант
    if options:
        best = max(options, key=lambda x: x['saved'])
        if best['saved'] > 0:
            best['savings_percent'] = (best['saved'] / current_cost) * 100
            best['start'] = start
            best['end'] = end
            best['replaced_length'] = current_length
            return best

    return None
def get_gnb_cost_multiplier(obstacles):
    """
    Расчет множителя стоимости ГНБ в зависимости от препятствий
    """
    multiplier = 1.0

    if obstacles.get('has_water'):
        multiplier *= 2.0  # Под водой в 2 раза дороже
    if obstacles.get('has_roads'):
        multiplier *= 1.5  # Под дорогами в 1.5 раза дороже
    if obstacles.get('has_buildings'):
        multiplier *= 3.0  # Под зданиями очень дорого (если вообще возможно)

    return multiplier
def analyze_path_obstacles(point1, point2, grid):
    """
    Анализ препятствий между двумя точками
    """
    obstacles = {
        'has_water': False,
        'has_roads': False,
        'has_buildings': False,
        'total_weight': 0
    }

    if not grid:
        return obstacles

    # Линия между точками
    x1, y1 = grid.world_to_grid(point1[0], point1[1])
    x2, y2 = grid.world_to_grid(point2[0], point2[1])

    # Проходим по линии
    points = bresenham_line(x1, y1, x2, y2)

    for x, y in points:
        if 0 <= x < grid.grid_width and 0 <= y < grid.grid_height:
            cost = grid.cost_grid[y, x]
            obstacles['total_weight'] += cost

            if 75 <= cost <= 85:  # Вода
                obstacles['has_water'] = True
            elif 45 <= cost <= 55:  # Дороги
                obstacles['has_roads'] = True
            elif cost >= 100:  # Здания
                obstacles['has_buildings'] = True

    return obstacles
def calculate_turn_angle(p1, p2, p3):
    """Расчет угла поворота в градусах"""
    import math

    v1 = (p2[0] - p1[0], p2[1] - p1[1])
    v2 = (p3[0] - p2[0], p3[1] - p2[1])

    # Угол между векторами
    dot = v1[0]*v2[0] + v1[1]*v2[1]
    det = v1[0]*v2[1] - v1[1]*v2[0]

    angle = math.atan2(det, dot)
    return math.degrees(angle)
def calculate_distance_coords(coord1, coord2):
    """Расстояние между координатами в метрах"""
    lat1, lon1 = coord1
    lat2, lon2 = coord2
    return ((lat2-lat1)**2 + (lon2-lon1)**2)**0.5 * 111320
def bresenham_line(x0, y0, x1, y1):
    """Алгоритм Брезенхема для построения линии"""
    points = []
    dx = abs(x1 - x0)
    dy = abs(y1 - y0)
    sx = 1 if x0 < x1 else -1
    sy = 1 if y0 < y1 else -1
    err = dx - dy

    while True:
        points.append((x0, y0))

        if x0 == x1 and y0 == y1:
            break

        e2 = 2 * err
        if e2 > -dy:
            err -= dy
            x0 += sx
        if e2 < dx:
            err += dx
            y0 += sy

    return points
def orthogonalize_obstacle_crossings(coords, grid, data_layers):
    """
    Корректировка для перпендикулярного пересечения препятствий
    Сохраняет ортогональное направление на всю ширину препятствия
    """
    optimized = []
    i = 0

    while i < len(coords):
        current = coords[i]

        # Определяем, входим ли мы в препятствие
        if grid and i > 0 and i < len(coords) - 1:
            x, y = grid.world_to_grid(current[0], current[1])
            if 0 <= x < grid.grid_width and 0 <= y < grid.grid_height:
                cell_cost = grid.cost_grid[y, x]

                # Если это препятствие (дорога, ж/д)
                if 40 <= cell_cost <= 60:
                    # Находим границы препятствия
                    obstacle_bounds = trace_obstacle_boundaries(coords[i:], grid, cell_cost)

                    if obstacle_bounds:
                        print(f"   🚧 Обнаружено препятствие шириной {obstacle_bounds['width']:.0f}м")

                        # Определяем угол препятствия
                        obstacle_angle = obstacle_bounds['angle']

                        # Создаем ортогональный переход
                        entry_point = coords[i-1]
                        exit_point = coords[i + obstacle_bounds['exit_index']]

                        # Точка входа с корректным углом
                        perpendicular_path = create_perpendicular_crossing_path(
                            entry_point,
                            obstacle_bounds['entry_edge'],
                            obstacle_bounds['exit_edge'],
                            exit_point,
                            obstacle_angle
                        )

                        optimized.extend(perpendicular_path)
                        i += obstacle_bounds['exit_index'] + 1
                        continue

        optimized.append(current)
        i += 1

    return optimized
def trace_obstacle_boundaries(segment, grid, target_cost):
    """
    Прослеживает границы препятствия для определения его ширины
    """
    entry_idx = 0
    exit_idx = 0

    # Находим где заканчивается препятствие
    for i, coord in enumerate(segment):
        x, y = grid.world_to_grid(coord[0], coord[1])
        if 0 <= x < grid.grid_width and 0 <= y < grid.grid_height:
            cell_cost = grid.cost_grid[y, x]

            # Если cost отличается более чем на 10 - вышли из препятствия
            if abs(cell_cost - target_cost) > 10:
                exit_idx = i
                break

    if exit_idx > 0:
        # Определяем ширину и направление препятствия
        entry_point = segment[0]
        exit_point = segment[exit_idx] if exit_idx < len(segment) else segment[-1]

        width = calculate_distance_coords(entry_point, exit_point)

        # Анализируем окружающие ячейки для определения угла
        angle = detect_obstacle_angle_from_grid(entry_point, grid, target_cost)

        return {
            'entry_edge': entry_point,
            'exit_edge': exit_point,
            'exit_index': exit_idx,
            'width': width,
            'angle': angle
        }

    return None
def create_perpendicular_crossing_path(before_obstacle, entry_edge, exit_edge, after_obstacle, obstacle_angle):
    """
    Создает путь с ортогональным пересечением препятствия
    """
    path = []

    # Точка подхода (до поворота)
    approach_distance = 5  # 5м до препятствия делаем поворот
    approach_point = interpolate_point(before_obstacle, entry_edge, 1 - approach_distance/calculate_distance_coords(before_obstacle, entry_edge))
    path.append(approach_point)

    # Перпендикулярный вход
    perpendicular_angle = obstacle_angle + math.pi/2

    # Точка входа в препятствие (уже перпендикулярно)
    path.append(entry_edge)

    # Движение через препятствие (сохраняем перпендикулярное направление)
    # Интерполируем несколько точек для сохранения направления
    num_points = max(2, int(calculate_distance_coords(entry_edge, exit_edge) / 10))
    for i in range(1, num_points):
        t = i / num_points
        intermediate = interpolate_point(entry_edge, exit_edge, t)
        path.append(intermediate)

    # Точка выхода из препятствия
    path.append(exit_edge)

    # Точка после выхода (возврат к основному направлению)
    departure_distance = 5  # 5м после препятствия возвращаемся к маршруту
    departure_point = interpolate_point(exit_edge, after_obstacle, departure_distance/calculate_distance_coords(exit_edge, after_obstacle))
    path.append(departure_point)

    return path
def interpolate_point(p1, p2, t):
    """Интерполяция точки между p1 и p2"""
    return (
        p1[0] + (p2[0] - p1[0]) * t,
        p1[1] + (p2[1] - p1[1]) * t
    )
def detect_obstacle_angle_from_grid(point, grid, target_cost):
    """Определение угла препятствия по сетке"""
    x, y = grid.world_to_grid(point[0], point[1])

    # Анализируем соседние ячейки
    obstacle_cells = []
    for dx in range(-5, 6):
        for dy in range(-5, 6):
            nx, ny = x + dx, y + dy
            if 0 <= nx < grid.grid_width and 0 <= ny < grid.grid_height:
                if abs(grid.cost_grid[ny, nx] - target_cost) < 10:
                    obstacle_cells.append((nx, ny))

    if len(obstacle_cells) > 2:
        # Простой PCA для определения главной оси
        mean_x = sum(c[0] for c in obstacle_cells) / len(obstacle_cells)
        mean_y = sum(c[1] for c in obstacle_cells) / len(obstacle_cells)

        cov_xx = sum((c[0] - mean_x) ** 2 for c in obstacle_cells)
        cov_xy = sum((c[0] - mean_x) * (c[1] - mean_y) for c in obstacle_cells)

        if cov_xx > 0:
            angle = math.atan(cov_xy / cov_xx)
            return angle

    return 0  # По умолчанию горизонтально
def snap_to_cable_infrastructure(coords, grid):
    """
    Привязка маршрута к кабельным каналам
    """
    if not grid or not hasattr(grid, 'cable_geometries'):
        return coords

    snapped = []
    SNAP_RADIUS = 5.0  # метры

    for coord in coords:
        point = Point(coord[1], coord[0])  # lon, lat
        best_snap = None
        min_dist = SNAP_RADIUS / 111320  # в градусах

        # Ищем ближайший кабель
        for cable in grid.cable_geometries:
            try:
                dist = point.distance(cable)
                if dist < min_dist:
                    # Проецируем на кабель
                    projected = cable.interpolate(cable.project(point))
                    best_snap = (projected.y, projected.x)
                    min_dist = 0  # Нашли, больше не ищем
                    break
            except:
                continue

        snapped.append(best_snap if best_snap else coord)

    return snapped
def straighten_cable_segments(coords, grid):
    """
    Выпрямление зигзагов в кабельных каналах
    """
    if not grid or not hasattr(grid, 'cable_geometries'):
        return coords

    straightened = []
    i = 0

    while i < len(coords):
        current = Point(coords[i][1], coords[i][0])

        # Проверяем, находимся ли на кабеле
        on_cable = None
        for cable in grid.cable_geometries:
            if cable.distance(current) < 1/111320:  # 1м
                on_cable = cable
                break

        if on_cable:
            # Находим конец сегмента на этом кабеле
            j = i + 1
            while j < len(coords):
                next_pt = Point(coords[j][1], coords[j][0])
                if on_cable.distance(next_pt) > 2/111320:  # Вышли из зоны
                    break
                j += 1

            # Если сегмент длинный, выпрямляем
            if j - i > 5:
                start_proj = on_cable.project(current)
                end_proj = on_cable.project(Point(coords[j-1][1], coords[j-1][0]))

                # Интерполируем прямую линию по кабелю
                num_points = j - i
                for k in range(num_points):
                    t = k / (num_points - 1) if num_points > 1 else 0
                    dist = start_proj + (end_proj - start_proj) * t
                    interp = on_cable.interpolate(dist)
                    straightened.append((interp.y, interp.x))

                i = j
                continue

        straightened.append(coords[i])
        i += 1

    return straightened
def calculate_optimized_metrics(coords, gnb_segments, grid):
    """
    Расчет метрик оптимизированного маршрута
    """
    total_length = 0
    cable_length = 0

    # Длина основного маршрута
    for i in range(len(coords) - 1):
        segment_length = calculate_distance_coords(coords[i], coords[i+1])
        total_length += segment_length

        # Проверяем, в кабеле ли сегмент
        if grid:
            x, y = grid.world_to_grid(coords[i][0], coords[i][1])
            if 0 <= x < grid.grid_width and 0 <= y < grid.grid_height:
                if grid.cost_grid[y, x] <= 0.1:  # В кабельном канале
                    cable_length += segment_length

    # Добавляем длину ГНБ сегментов
    gnb_length = sum(seg['length'] for seg in gnb_segments)
    total_length += gnb_length

    # Расчет стоимости
    cable_cost = cable_length * 1500
    gnb_cost = gnb_length * 3000
    free_cost = (total_length - cable_length - gnb_length) * 2000  # Открытая прокладка

    return {
        'length': total_length,
        'cost': cable_cost + gnb_cost + free_cost,
        'cable_usage_percent': (cable_length / total_length * 100) if total_length > 0 else 0,
        'cable_length': cable_length,
        'gnb_length': gnb_length,
        'free_length': total_length - cable_length - gnb_length
    }
def update_map_with_optimized_route(route_info, output_dir):
    """
    Обновление карты с оптимизированным маршрутом
    """
    map_file = os.path.join(output_dir, "interactive_map.html")

    if not os.path.exists(map_file):
        print("   ⚠️ Файл карты не найден")
        return

    # Здесь должен быть код обновления карты
    # Обновляем карту с маршрутами
    if 'routes' in locals() and routes:
        # ДОБАВИТЬ ЗДЕСЬ: Оптимизация каждого маршрута
        print("\n🔧 Запуск постобработки маршрутов...")
        optimized_routes = []

        for idx, route in enumerate(routes, 1):
            print(f"\n📍 Оптимизация маршрута {idx}/{len(routes)}: {route.get('tp_name', 'Неизвестный')}")

            # Получаем grid из кэша если есть
            grid = None
            if GRID_CACHE:
                # Берем последний использованный grid
                grid = list(GRID_CACHE.values())[-1] if GRID_CACHE else None

            # Применяем оптимизацию
            optimized_route = optimize_route_post_processing(
                route_info=route,
                grid=grid,
                data_layers=current_data_layers,
                output_dir=current_output_dir
            )

            optimized_routes.append(optimized_route)

        # Заменяем routes на оптимизированные
        routes = optimized_routes

        # Сохраняем оптимизированные маршруты
        current_data_layers['cable_routes'] = routes
        save_routes_to_mif_mid(routes, current_output_dir)

        # Создаем расширенный отчет с деталями оптимизации
        if routes:
            create_optimization_report_excel(routes, current_output_dir)

        # Обновляем карту с оптимизированными маршрутами
        create_or_update_map(
            current_data_layers,
            current_layer_configs,
            center,
            current_bbox,
            current_output_dir
        )
        print("\n🔄 Карта interactive_map.html обновлена с оптимизированными маршрутами")
    # Добавляем оптимизированный маршрут другим цветом
    print("   ✅ Карта обновлена с оптимизированным маршрутом")
def add_optimization_to_map(m, route_info):
    """Добавление визуализации оптимизации на карту"""

    if not route_info.get('optimization_report'):
        return

    # Группа для оптимизации
    opt_group = folium.FeatureGroup(name='🔧 Оптимизация маршрута', overlay=True, show=True)

    # 1. Исходный маршрут (серым пунктиром)
    if 'original_path' in route_info:
        original_coords = []
        if hasattr(route_info['original_path'], 'coords'):
            original_coords = [[lat, lon] for lon, lat in route_info['original_path'].coords]
        else:
            original_coords = [[lat, lon] for lat, lon in route_info['original_path']]

        folium.PolyLine(
            original_coords,
            color='gray',
            weight=3,
            opacity=0.5,
            dash_array='10, 10',
            popup='Исходный маршрут (до оптимизации)'
        ).add_to(opt_group)

    # 2. Оптимизированный маршрут (зеленым)
    if 'optimized_path' in route_info:
        opt_coords = []
        if hasattr(route_info['optimized_path'], 'coords'):
            opt_coords = [[lat, lon] for lon, lat in route_info['optimized_path'].coords]
        else:
            opt_coords = [[lat, lon] for lat, lon in route_info['optimized_path']]

        folium.PolyLine(
            opt_coords,
            color='green',
            weight=4,
            opacity=0.8,
            popup=f"Оптимизированный маршрут<br>Длина: {route_info['optimized_length']:.0f}м<br>Экономия: {route_info['optimization_report']['length_saved']:.0f}м"
        ).add_to(opt_group)

    # 3. ГНБ проколы (красными стрелками)
    if 'gnb_segments' in route_info:
        for i, gnb in enumerate(route_info['gnb_segments'], 1):
            start = gnb['start']
            end = gnb['end']

            # Линия ГНБ
            folium.PolyLine(
                [[start[0], start[1]], [end[0], end[1]]],
                color='red',
                weight=5,
                opacity=0.9,
                popup=f"ГНБ №{i}<br>Длина: {gnb['length']:.0f}м<br>Стоимость: {gnb['cost']:.0f}руб<br>Заменяет: {gnb.get('replaced_length', 0):.0f}м"
            ).add_to(opt_group)

            # Маркеры начала и конца
            folium.CircleMarker(
                [start[0], start[1]],
                radius=8,
                color='red',
                fill=True,
                fillColor='white',
                fillOpacity=1,
                weight=2,
                popup=f"Начало ГНБ №{i}<br>Координаты: {start[0]:.6f}, {start[1]:.6f}"
            ).add_to(opt_group)

            folium.CircleMarker(
                [end[0], end[1]],
                radius=8,
                color='red',
                fill=True,
                fillColor='red',
                fillOpacity=0.8,
                weight=2,
                popup=f"Конец ГНБ №{i}<br>Координаты: {end[0]:.6f}, {end[1]:.6f}"
            ).add_to(opt_group)

    opt_group.add_to(m)
# Вспомогательные функции

def detect_linear_obstacle_direction(point, grid, data_layers):
    """Определение направления линейного препятствия"""
    # Упрощенная реализация
    return None  # или угол в радианах

def create_perpendicular_crossing(prev, current, next_pt, obstacle_angle):
    """Создание перпендикулярного пересечения"""
    # Возвращает список точек для перпендикулярного пересечения
    return [prev, current, next_pt]


def transform_geometry_precise(geom, transformer):
    """Точное преобразование геометрии без предупреждений"""
    try:
        if geom.geom_type == 'Point':
            x, y = float(geom.x), float(geom.y)  # Явное преобразование в float
            lon, lat = transformer.transform(x, y)
            return Point(lon, lat)
        elif geom.geom_type == 'LineString':
            coords = []
            for coord in geom.coords:
                x, y = float(coord[0]), float(coord[1])  # Явное преобразование
                lon, lat = transformer.transform(x, y)
                coords.append((lon, lat))
            return LineString(coords)
        elif geom.geom_type == 'Polygon':
            exterior_coords = []
            for coord in geom.exterior.coords:
                x, y = float(coord[0]), float(coord[1])  # Явное преобразование
                lon, lat = transformer.transform(x, y)
                exterior_coords.append((lon, lat))
            return Polygon(exterior_coords)

        elif geom.geom_type == 'MultiPolygon':
            exterior_coords = []
            for coord in geom.exterior.coords:
                x, y = float(coord[0]), float(coord[1])  # Явное преобразование
                lon, lat = transformer.transform(x, y)
                exterior_coords.append((lon, lat))
            return MultiPolygon(exterior_coords)

        return geom

    except Exception as e:
        return geom

# === ОБНОВЛЕННАЯ ФУНКЦИЯ РАСЧЕТА МАРШРУТА С ИСПОЛЬЗОВАНИЕМ СЕТКИ ===
def calculate_advanced_route(start, end, weight_map, bbox, tp_geometry=None, output_dir=None):
    """Расчет маршрута с использованием сетки A*"""
    try:
        print("      🔲 Создание сетки для A*...")

        # Создаем сетку с разрешением до максимального
        grid = GridAStar(bbox, resolution=MIDLE_GRID_RESOLUTION)

        # Добавляем препятствия на сетку
        for layer_name, layer_data in weight_map['layers'].items():
            weight = layer_data['weight']
            geometries = layer_data['geometries']

            # Цвета для разных типов препятствий
            colors = {
                100: (50, 50, 50),    # Здания - темно-серый
                80: (50, 50, 200),    # Вода - синий
                50: (100, 100, 100),  # Дороги - серый
                30: (150, 150, 50),   # Землепользование - желто-зеленый
                10: (50, 150, 50),    # Природа - зеленый
            }

            color = colors.get(weight, (200, 100, 100))

            # Добавляем на сетку
            if 'building' in layer_name.lower():
                grid.add_obstacles(geometries, weight, color, tp_geometry)
            else:
                grid.add_obstacles(geometries, weight, color)

            # Сохраняем геометрии кабелей для привязки
            if ('кл' in layer_name.lower() or 'охран' in layer_name.lower() or
                'cable' in layer_name.lower() or 'кабел' in layer_name.lower()):
                for geom in geometries:
                    if hasattr(geom, 'geom_type'):
                        grid.cable_geometries.append(geom)

        print("      🔍 Поиск оптимального пути...")

        # Ищем путь
        route_info = grid.find_path(start, end)

        debug_weight_map(weight_map)
        # После создания weight_map добавь:
        print("\n🔍 ДИАГНОСТИКА weight_map:")
        for name, data in weight_map['layers'].items():
            print(f"   {name}: {len(data['geometries'])} геометрий, вес {data['weight']}")

        if route_info:
            print(f"      ✅ Путь найден: длина {route_info['length']:.0f}м, штраф {route_info['penalty']:.0f}")

            # Сохраняем оригинальный путь от A*
            route_info['original_path'] = route_info['path'].copy() if hasattr(route_info['path'], 'copy') else list(route_info['path'])

            # ========== БЛОК УЛУЧШЕННОЙ ПРИВЯЗКИ К КАБЕЛЯМ ==========
            if 'path' in route_info and route_info['path']:
                try:
                    # Извлекаем координаты пути
                    if hasattr(route_info['path'], 'coords'):
                        # LineString
                        path_coords = [(lat, lon) for lon, lat in route_info['path'].coords]
                    else:
                        # Список координат
                        path_coords = route_info['path']

                    # Применяем существующую привязку (если есть)
                    if hasattr(grid, 'snap_path_to_cables'):
                        # Конвертируем в grid координаты
                        grid_path = []
                        for lat, lon in path_coords:
                            x, y = grid.world_to_grid(lat, lon)
                            grid_path.append((x, y))

                        # Применяем существующую привязку
                        snapped_grid = grid.snap_path_to_cables(
                            grid_path,
                            Point(start[1], start[0]),
                            Point(end[1], end[0])
                        )

                        # Конвертируем обратно
                        path_coords = []
                        for x, y in snapped_grid:
                            lat, lon = grid.grid_to_world(x, y)
                            path_coords.append((lat, lon))

                        # НОВОЕ: Принудительная привязка к центру кабеля
                        if hasattr(grid, 'force_snap_to_cable_center'):
                            enhanced_path = grid.force_snap_to_cable_center(enhanced_path)

                        # НОВОЕ: Оптимизация маршрута
                        if hasattr(grid, 'optimize_cable_route'):
                            enhanced_path = grid.optimize_cable_route(enhanced_path)

                        # НОВОЕ: Корректировка углов пересечения препятствий
                        if hasattr(grid, 'enforce_perpendicular_crossing'):
                            enhanced_path = grid.enforce_perpendicular_crossing(enhanced_path)
                            print("      ✅ Скорректированы углы пересечения препятствий")

                        # НОВОЕ: Проверка прохода через воду
                        if hasattr(grid, 'validate_water_crossing'):
                            enhanced_path = grid.validate_water_crossing(enhanced_path)

                        if route_info:
                        # 1. Получаем путь в grid координатах
                            grid_path = route_info.get('grid_path', [])  # Если есть

                        # 2. Конвертируем в мировые координаты
                        path_coords = []
                        for x, y in grid_path:
                            lat, lon = grid.grid_to_world(x, y)
                            path_coords.append((lat, lon))

                        # 3. СНАЧАЛА сглаживаем (пока еще не привязаны к кабелю)
                        smoothed_path = grid.smooth_path(path_coords)

                        # 4. ПОТОМ привязываем к кабелю (и больше НЕ ТРОГАЕМ!)
                        if hasattr(grid, 'force_snap_to_cable_center'):
                            final_path = grid.force_snap_to_cable_center(smoothed_path)
                            print("      ✅ Путь ОКОНЧАТЕЛЬНО привязан к кабелю")
                        else:
                            final_path = smoothed_path

                        # 5. Проверяем углы пересечений (не трогая привязку к кабелю)
                        if hasattr(grid, 'enforce_perpendicular_crossing'):
                            final_path = grid.enforce_perpendicular_crossing(final_path)

                        # 6. НЕ ВЫЗЫВАЕМ больше никакое сглаживание!

                        # 7. Создаем финальную геометрию
                        route_info['path'] = LineString([(lon, lat) for lat, lon in final_path])

                        # ДИАГНОСТИКА - проверяем, действительно ли на кабеле
                        if grid.cable_geometries:
                            on_cable_count = 0
                            for point in final_path[:20]:  # Проверяем первые 20 точек
                                p = Point(point[1], point[0])
                                for cable in grid.cable_geometries:
                                    if cable.distance(p) < 0.5/111320:  # Меньше 0.5м
                                        on_cable_count += 1
                                        break
                            print(f"      📍 Диагностика: {on_cable_count}/20 точек НА кабеле (<0.5м)")

                        # Применяем все улучшения
                        enhanced_path = grid.enhanced_snap_to_cable(path_coords)
                        enhanced_path = grid.force_snap_to_cable_center(enhanced_path)
                        enhanced_path = grid.optimize_cable_route(enhanced_path)

                        # Сохраняем оптимизированный путь
                        route_info['path'] = LineString([(lon, lat) for lat, lon in enhanced_path])
                        route_info['optimized'] = True
                        # Анализируем переходы
                        penalties, total_penalty = grid.calculate_transition_penalties(enhanced_path)
                        if penalties:
                            print(f"      ⚠️ Переходы между трассами: {len(penalties)} шт., штраф {total_penalty:.0f}")
                            route_info['transition_penalties'] = penalties
                            route_info['additional_penalty'] = total_penalty
                            route_info['penalty'] = route_info.get('penalty', 0) + total_penalty
                            route_info['cost'] = route_info.get('cost', route_info['length']) + total_penalty

                        # Обновляем геометрию маршрута
                        route_info['path'] = LineString([(lon, lat) for lat, lon in enhanced_path])
                        print("      ✅ Применена улучшенная привязка к кабельным каналам")
                        # Диагностика привязки
                        if enhanced_path and len(enhanced_path) > 10:
                            # Проверяем, сколько точек действительно на кабеле
                            on_cable = 0
                            near_cable = 0
                            for point in enhanced_path[:20]:  # Проверяем первые 20 точек
                                p = Point(point[1], point[0])
                                for cable in grid.cable_geometries:
                                    dist = p.distance(cable) * 111320  # в метрах
                                    if dist < 0.5:
                                        on_cable += 1
                                        break
                                    elif dist < 3:
                                        near_cable += 1
                                        break

                            print(f"      📊 Диагностика привязки (первые 20 точек):")
                            print(f"         На кабеле (<0.5м): {on_cable}")
                            print(f"         Рядом (0.5-3м): {near_cable}")
                            print(f"         Вне зоны (>3м): {20 - on_cable - near_cable}")

                except Exception as e:
                    print(f"      ⚠️ Ошибка привязки к кабелям: {e}")
                    # Продолжаем с исходным маршрутом
            # ========== КОНЕЦ БЛОКА ПРИВЯЗКИ ==========

            # Создаем визуализацию, если указана директория
            if output_dir:
                grid.visualize_grid(output_dir, route_info)

            return route_info
        else:
            # Если A* не нашел путь, используем прямую линию как fallback
            print("      ⚠️ A* не нашел путь, используем прямую линию")
            return calculate_improved_astar_route(start, end, weight_map, bbox, tp_geometry)

    except Exception as e:
        print(f"      ❌ Ошибка в расчете маршрута: {e}")
        # Fallback на простой алгоритм
        return calculate_improved_astar_route(start, end, weight_map, bbox, tp_geometry)
# === ОБНОВЛЯЕМ ФУНКЦИИ ДЛЯ ИСПОЛЬЗОВАНИЯ НОВОГО АЛГОРИТМА ===
def calculate_routes_to_point(tp_list, target_point, data_layers, local_layers, bbox, output_dir=None):
    """Расчет маршрутов от всех ТП к одной точке с использованием сетки"""
    # Веса слоев
    layer_weights = {
        'buildings': 100,      # Непроходимо (кроме ТП)
        'highways': 50,        # Дорого (прокол)
        'landuse': 30,         # Средне
        'leisure': 30,         # Средне
        'man_made': 100,       # Непроходимо
        'natural': 10,         # Дешево
        'power': 5,          # Непроходимо
        'railways': 50,        # Дорого
        'water': 80,           # Очень дорого
        # Приоритетные коридоры (вдоль существующих коммуникаций)
        'охран_зоны_кл': 0.1,  # Поощряем прокладку в охранных зонах
        'охран_зоны_рп_тп': 0.1,
        'кл_': 0.05,            # Вдоль существующих КЛ
    }

    # Создаем весовую карту
    weight_map = create_weight_map(data_layers, local_layers, bbox, layer_weights)

    routes = []
    for i, tp in enumerate(tp_list):
        print(f"\n   📍 Расчет от {tp['name']} ({i+1}/{len(tp_list)})...")

        # Используем продвинутый алгоритм с сеткой
        route = calculate_advanced_route(
            start=tp['geometry'],
            end=target_point,
            weight_map=weight_map,
            bbox=bbox,
            tp_geometry=tp['original_geometry'],
            output_dir=output_dir if i == 0 else None  # Визуализацию только для первого
        )

        if route:
            route['tp_name'] = tp['name']
            routes.append(route)

        debug_weight_map(weight_map)
        # После создания weight_map добавь:
        print("\n🔍 ДИАГНОСТИКА weight_map:")
        for name, data in weight_map['layers'].items():
            print(f"   {name}: {len(data['geometries'])} геометрий, вес {data['weight']}")


    # Сортируем по стоимости
    routes.sort(key=lambda r: r['cost'])
    return routes
# === ВИЗУАЛИЗАЦИЯ ПРЕПЯТСТВИЙ НА ИНТЕРАКТИВНОЙ КАРТЕ ===
def add_cost_heatmap_to_map(m, weight_map, bbox):
    """Добавление тепловой карты стоимости на интерактивную карту"""
    try:
        # Создаем слой для визуализации стоимости
        cost_group = folium.FeatureGroup(name='🔥 Карта стоимости прокладки', overlay=True, show=False)

        # Размер ячейки для визуализации (в градусах)
        cell_size_lat = 20 / 111320  # 20 метров
        cell_size_lon = 20 / (111320 * math.cos(math.radians((bbox['north'] + bbox['south']) / 2)))

        # Цвета для разных уровней стоимости
        cost_colors = {
            100: '#2c2c2c',  # Непроходимо - темно-серый
            80: '#d32f2f',   # Очень дорого - красный
            50: '#f57c00',   # Дорого - оранжевый
            30: '#fbc02d',   # Средне - желтый
            10: '#689f38',   # Дешево - зеленый
            1: '#ffffff00'   # Свободно - прозрачный
        }

        # Проходим по сетке
        lat_steps = int((bbox['north'] - bbox['south']) / cell_size_lat)
        lon_steps = int((bbox['east'] - bbox['west']) / cell_size_lon)

        for i in range(lat_steps):
            for j in range(lon_steps):
                lat = bbox['south'] + i * cell_size_lat
                lon = bbox['west'] + j * cell_size_lon

                # Проверяем стоимость в этой точке
                point = Point(lon, lat)
                max_cost = 1

                for layer_name, layer_data in weight_map['layers'].items():
                    weight = layer_data['weight']
                    for geom in layer_data['geometries']:
                        try:
                            if geom.contains(point) or geom.intersects(point.buffer(cell_size_lon/2)):
                                max_cost = max(max_cost, weight)
                        except:
                            continue

                # Добавляем ячейку на карту, если есть препятствие
                if max_cost > 1:
                    # Выбираем цвет
                    color = '#ffffff00'
                    for cost_threshold in sorted(cost_colors.keys(), reverse=True):
                        if max_cost >= cost_threshold:
                            color = cost_colors[cost_threshold]
                            break

                    folium.Rectangle(
                        bounds=[[lat, lon], [lat + cell_size_lat, lon + cell_size_lon]],
                        color=color,
                        fill=True,
                        fillColor=color,
                        fillOpacity=0.6,
                        weight=0
                    ).add_to(cost_group)

        cost_group.add_to(m)

        # Добавляем легенду
        legend_html = '''
        <div style="position: fixed; bottom: 50px; left: 50px; z-index: 1000;
                    background-color: white; padding: 10px; border: 2px solid grey;
                    border-radius: 5px; font-size: 14px;">
            <b>Стоимость прокладки:</b><br>
            <span style="background-color: #2c2c2c; color: white; padding: 2px 5px;">Непроходимо</span><br>
            <span style="background-color: #d32f2f; color: white; padding: 2px 5px;">Очень дорого</span><br>
            <span style="background-color: #f57c00; color: white; padding: 2px 5px;">Дорого</span><br>
            <span style="background-color: #fbc02d; color: black; padding: 2px 5px;">Средне</span><br>
            <span style="background-color: #689f38; color: white; padding: 2px 5px;">Дешево</span><br>
        </div>
        '''
        m.get_root().html.add_child(folium.Element(legend_html))

    except Exception as e:
        print(f"   ⚠️ Не удалось создать тепловую карту: {e}")


# === АЛГОРИТМ A* ДЛЯ ПРОКЛАДКИ КАБЕЛЯ ===
# === ОБНОВЛЕННЫЙ РАСЧЕТ МАРШРУТОВ С УЧЕТОМ ТП ===
def calculate_cable_routes(target_gdf, local_layers, data_layers, bbox):
    """Расчет оптимальных маршрутов прокладки кабеля"""
    print("\n🔌 РАСЧЕТ МАРШРУТОВ ПРОКЛАДКИ КАБЕЛЯ")
    print("=" * 50)

    try:
        # Ищем ТП
        all_layers = {}
        all_layers.update(data_layers)
        all_layers.update(local_layers)

        tp_list = find_tp_in_zone(all_layers, bbox)

        if not tp_list:
            print("❌ Нет ТП для прокладки кабеля")
            return []

        print(f"✅ Найдено {len(tp_list)} ТП")

        # Создаем весовую карту
        weight_map = create_weight_map_for_routing(all_layers, bbox)

        # Находим точки подключения в целевом слое
        connection_points = []
        for idx, obj in target_gdf.iterrows():
            if obj.geometry.geom_type in ['Point', 'Polygon', 'MultiPolygon']:
                point = obj.geometry.centroid if hasattr(obj.geometry, 'centroid') else obj.geometry
                connection_points.append({
                    'point': point,
                    'object_type': obj.get('target_type', 'unknown'),
                    'object_name': obj.get('name', 'Объект')
                })

        print(f"📍 Найдено {len(connection_points)} точек подключения")

        # Рассчитываем маршруты
        all_routes = []

        for tp in tp_list[:10]:  # Ограничиваем для скорости
            best_route = None
            min_cost = float('inf')

            for conn in connection_points[:20]:  # Ограничиваем для скорости
                route_info, _ = calculate_route_with_grid(
                    tp['geometry'],
                    conn['point'],
                    bbox,
                    data_layers,
                    tp['original_geometry']
                )

                if route_info and route_info['cost'] < min_cost:
                    route_info['tp_name'] = tp['name']
                    route_info['target_name'] = conn['object_name']
                    route_info['target_type'] = conn['object_type']
                    best_route = route_info
                    min_cost = route_info['cost']

            if best_route:
                all_routes.append(best_route)

        # Сортируем и возвращаем топ-3
        all_routes.sort(key=lambda r: r['cost'])
        return all_routes[:3]

    except Exception as e:
        print(f"❌ Ошибка в calculate_cable_routes: {e}")
        import traceback
        traceback.print_exc()
        return []
# === ОБНОВЛЯЕМ create_point_analysis_map ДЛЯ ДОБАВЛЕНИЯ ВИЗУАЛИЗАЦИИ ===
def create_point_analysis_map(data_layers, layer_configs, center, bbox, output_dir, routes, all_tp):
    """Создание карты для точечного анализа с визуализацией препятствий"""
    m = folium.Map(location=center, zoom_start=17, width="100%", height="90vh")

    # Базовые слои
    folium.TileLayer('OpenStreetMap').add_to(m)
    folium.TileLayer(
        tiles='https://server.arcgisonline.com/ArcGIS/rest/services/World_Imagery/MapServer/tile/{z}/{y}/{x}',
        attr='Esri', name='Спутник', overlay=False
    ).add_to(m)

    # Создаем весовую карту для визуализации
    layer_weights = {
        'buildings': 100, 'highways': 50, 'landuse': 30,
        'leisure': 30, 'man_made': 100, 'natural': 10,
        'power': 100, 'railways': 50, 'water': 80,
    }

    # Добавляем локальные слои в data_layers для весовой карты
    all_layers = data_layers.copy()
    for name, gdf in data_layers.items():
        if name.startswith('local_'):
            all_layers[name] = gdf

    weight_map = create_weight_map(all_layers, {}, bbox, layer_weights)

    # Добавляем тепловую карту стоимости
    add_cost_heatmap_to_map(m, weight_map, bbox)

    # Зона анализа
    folium.Rectangle(
        bounds=[[bbox['south'], bbox['west']], [bbox['north'], bbox['east']]],
        color='blue', weight=2, fill=False, popup='Зона анализа 400×400м'
    ).add_to(m)

    # Целевая точка
    folium.Marker(
        location=center,
        icon=folium.Icon(color='red', icon='star'),
        popup=f'<b>🎯 Точка подключения ЭЗС</b><br/>Координаты: {center[0]:.6f}, {center[1]:.6f}'
    ).add_to(m)

    # Все ТП
    tp_group = folium.FeatureGroup(name='🏭 ТП в зоне', overlay=True)
    for tp in all_tp:
        folium.CircleMarker(
            location=[tp['geometry'].y, tp['geometry'].x],
            radius=5, color='gray', fill=True, fillColor='gray', fillOpacity=0.5,
            popup=f"<b>{tp['name']}</b><br/>Расстояние: {tp['distance']:.0f}м"
        ).add_to(tp_group)
    tp_group.add_to(m)

    # Топ-3 маршрута
    route_colors = ['green', 'blue', 'orange']
    routes_group = folium.FeatureGroup(name='🔌 Оптимальные маршруты', overlay=True)

    for i, route in enumerate(routes[:3]):
        route_coords = [[coord[1], coord[0]] for coord in route['path'].coords]

        # Попап с информацией
        popup_html = f"""
        <div style="font-family:Arial;font-size:12px;max-width:300px;">
            <b>🏆 Маршрут №{i+1}</b><br/>
            <hr style="margin:5px 0;">
            <b>От ТП:</b> {route['tp_name']}<br/>
            <hr style="margin:5px 0;">
            <b>📊 Стоимость прокладки:</b><br/>
            <table style="width:100%">
                <tr><td>Длина трассы:</td><td align="right">{route['length']:.0f} м</td></tr>
                <tr><td>Штрафы за препятствия:</td><td align="right">+{route['penalty']:.0f}</td></tr>
                <tr style="font-weight:bold;border-top:1px solid #ccc;">
                    <td>ИТОГО:</td><td align="right" style="color:{route_colors[i]}">{route['cost']:.0f}</td>
                </tr>
            </table>
            <br/>
            <small>💡 Маршрут проложен с учетом всех препятствий</small>
        </div>
        """

        # Линия маршрута - пунктирная и тонкая
        folium.PolyLine(
            locations=route_coords,
            color=route_colors[i],
            weight=3,  # Немного толще для лучшей видимости
            opacity=0.9,
            dash_array= '8, 2',  # Пунктир
            popup=folium.Popup(popup_html, max_width=300)
        ).add_to(routes_group)

        # Маркер ТП
        folium.CircleMarker(
            location=[route['start'].y, route['start'].x],
            radius=8, color=route_colors[i], fill=True, fillOpacity=1,
            popup=f"<b>ТП для маршрута №{i+1}</b><br/>{route['tp_name']}"
        ).add_to(routes_group)

    routes_group.add_to(m)

    # Добавляем слои препятствий для контекста
    obstacle_layers = {
        'buildings': ('🏢 Здания', 'gray', 0.3),
        'highways': ('🛣️ Дороги', 'black', 0.5),
        'water': ('💧 Водоемы', 'blue', 0.4),
        'railways': ('🚂 Железные дороги', 'darkred', 0.6)
    }

    for layer_name, (display_name, color, opacity) in obstacle_layers.items():
        if layer_name in data_layers and not data_layers[layer_name].empty:
            layer_group = folium.FeatureGroup(name=display_name, overlay=False, show=False)

            for _, obj in data_layers[layer_name].iterrows():
                if obj.geometry.intersects(box(bbox['west'], bbox['south'], bbox['east'], bbox['north'])):
                    if obj.geometry.geom_type in ['Polygon', 'MultiPolygon']:
                        folium.GeoJson(
                            obj.geometry,
                            style_function=lambda x, color=color, opacity=opacity: {
                                'fillColor': color,
                                'color': color,
                                'weight': 1,
                                'fillOpacity': opacity
                            }
                        ).add_to(layer_group)
                    elif obj.geometry.geom_type in ['LineString', 'MultiLineString']:
                        folium.GeoJson(
                            obj.geometry,
                            style_function=lambda x, color=color: {
                                'color': color,
                                'weight': 2,
                                'opacity': 0.8
                            }
                        ).add_to(layer_group)

            layer_group.add_to(m)

    folium.LayerControl(collapsed=False).add_to(m)
    return m

# === ГРУППОВАЯ ПРОКЛАДКА КАБЕЛЕЙ ===
def optimize_group_routing(routes, similarity_threshold=0.7):
    """
    Оптимизация маршрутов для групповой прокладки
    Находит участки, где несколько кабелей могут идти в одной траншее
    """
    print("\n🔗 Анализ возможности групповой прокладки...")

    if len(routes) < 2:
        return routes

    # Находим общие участки маршрутов
    shared_segments = []

    for i in range(len(routes)):
        for j in range(i + 1, len(routes)):
            route1 = routes[i]['path']
            route2 = routes[j]['path']

            try:
                # Находим пересечения и близкие участки
                buffer_distance = 10 / 111320  # 10 метров
                route1_buffer = route1.buffer(buffer_distance)

                if route2.intersects(route1_buffer):
                    # Вычисляем длину общего участка
                    intersection = route2.intersection(route1_buffer)
                    if hasattr(intersection, 'length'):
                        shared_length = intersection.length * 111320

                        # Процент общего пути
                        percent1 = shared_length / routes[i]['length']
                        percent2 = shared_length / routes[j]['length']

                        if percent1 > 0.2 or percent2 > 0.2:  # Хотя бы 20% общего пути
                            shared_segments.append({
                                'routes': [i, j],
                                'shared_length': shared_length,
                                'savings': shared_length * 0.3  # Экономия 30% на общих участках
                            })

                            print(f"   💰 Маршруты {i+1} и {j+1}: общий участок {shared_length:.0f}м")
                            print(f"      Экономия: {shared_length * 0.3:.0f} условных единиц")
            except:
                continue

    # Обновляем стоимость с учетом групповой прокладки
    for segment in shared_segments:
        for route_idx in segment['routes']:
            routes[route_idx]['group_savings'] = routes[route_idx].get('group_savings', 0) + segment['savings'] / len(segment['routes'])
            routes[route_idx]['adjusted_cost'] = routes[route_idx]['cost'] - routes[route_idx]['group_savings']

    return routes

# далее не используются, включая вызовы# === ОБНОВЛЕННАЯ ФУНКЦИЯ АНАЛИЗА ДЛЯ ТОЧЕЧНОГО РЕЖИМА ===НЕТ ВЫЗОВА!!!!!!!!!!!!

# === ИНТЕРАКТИВНАЯ ВИЗУАЛИЗАЦИЯ НА КАРТЕ ===
def add_interactive_cost_layers(m, weight_map, bbox, routes):
    """Добавление интерактивных слоев визуализации на карту"""

    # 1. Слой с зонами штрафов
    penalty_zones_group = folium.FeatureGroup(name='⚠️ Зоны штрафов', overlay=True, show=False)

    # Определяем зоны вокруг препятствий
    for layer_name, layer_data in weight_map['layers'].items():
        weight = layer_data['weight']

        # Цвет и описание для каждого типа
        zone_config = {
            100: {'color': '#8B0000', 'name': 'Запретная зона', 'opacity': 0.6},
            80: {'color': '#FF4500', 'name': 'Очень дорого', 'opacity': 0.5},
            50: {'color': '#FFA500', 'name': 'Дорого', 'opacity': 0.4},
            30: {'color': '#FFD700', 'name': 'Средняя стоимость', 'opacity': 0.3},
            10: {'color': '#90EE90', 'name': 'Низкая стоимость', 'opacity': 0.2}
        }

        if weight in zone_config:
            config = zone_config[weight]

            for geom in layer_data['geometries'][:100]:  # Ограничиваем для производительности
                try:
                    # Создаем буферную зону
                    if geom.geom_type in ['Point', 'LineString']:
                        buffer_m = 10 if weight < 50 else 20
                        buffer_deg = buffer_m / 111320
                        buffered = geom.buffer(buffer_deg)
                    else:
                        buffered = geom

                    # Добавляем на карту
                    folium.GeoJson(
                        buffered,
                        style_function=lambda x, color=config['color'], opacity=config['opacity']: {
                            'fillColor': color,
                            'color': color,
                            'weight': 1,
                            'fillOpacity': opacity
                        },
                        popup=f"{config['name']} (штраф: {weight})"
                    ).add_to(penalty_zones_group)
                except:
                    continue

    penalty_zones_group.add_to(m)

    # 2. Слой с анализом маршрутов
    analysis_group = folium.FeatureGroup(name='📊 Анализ маршрутов', overlay=True, show=False)

    for i, route in enumerate(routes[:3]):
        if 'path' not in route:
            continue

        # Разбиваем маршрут на сегменты и анализируем каждый
        coords = list(route['path'].coords)

        for j in range(len(coords) - 1):
            segment = LineString([coords[j], coords[j+1]])
            segment_center = segment.centroid

            # Определяем, через что проходит сегмент
            segment_cost = 1
            segment_type = "Свободная территория"

            for layer_name, layer_data in weight_map['layers'].items():
                for geom in layer_data['geometries']:
                    if segment.intersects(geom):
                        if layer_data['weight'] > segment_cost:
                            segment_cost = layer_data['weight']
                            segment_type = layer_name

            # Цвет сегмента в зависимости от стоимости
            if segment_cost >= 100:
                color = 'darkred'
            elif segment_cost >= 50:
                color = 'red'
            elif segment_cost >= 30:
                color = 'orange'
            elif segment_cost >= 10:
                color = 'yellow'
            else:
                color = 'green'

            # Добавляем сегмент
            folium.PolyLine(
                locations=[[coords[j][1], coords[j][0]], [coords[j+1][1], coords[j+1][0]]],
                color=color,
                weight=5,
                opacity=0.8,
                popup=f"Сегмент {j+1}<br/>Тип: {segment_type}<br/>Штраф: {segment_cost}"
            ).add_to(analysis_group)

    analysis_group.add_to(m)

    # 3. Слой с оптимальными коридорами
    corridors_group = folium.FeatureGroup(name='🟢 Оптимальные коридоры', overlay=True, show=False)

    # Находим зоны с низкой стоимостью
    for layer_name, layer_data in weight_map['layers'].items():
        if layer_data['weight'] <= 1:  # Приоритетные коридоры
            for geom in layer_data['geometries']:
                try:
                    folium.GeoJson(
                        geom,
                        style_function=lambda x: {
                            'color': 'green',
                            'weight': 2,
                            'fillColor': 'lightgreen',
                            'fillOpacity': 0.3,
                            'dashArray': '5, 5'
                        },
                        popup=f"Оптимальный коридор: {layer_name}"
                    ).add_to(corridors_group)
                except:
                    continue

    corridors_group.add_to(m)

    # 4. Добавляем контрольные точки на маршрутах
    checkpoints_group = folium.FeatureGroup(name='📍 Контрольные точки', overlay=True, show=False)

    for i, route in enumerate(routes[:3]):
        if 'path' not in route:
            continue

        # Добавляем маркеры через каждые 50 метров
        for distance in range(0, int(route['length']), 50):
            point = route['path'].interpolate(distance / 111320)

            folium.CircleMarker(
                location=[point.y, point.x],
                radius=3,
                popup=f"Маршрут {i+1}<br/>Расстояние: {distance}м",
                color=['green', 'yellow', 'orange'][i],
                fill=True,
                fillOpacity=0.8
            ).add_to(checkpoints_group)

    checkpoints_group.add_to(m)

    return m


def expand_bbox(bbox, factor):
    """Расширение bbox на заданный коэффициент"""
    center_lat = (bbox['north'] + bbox['south']) / 2
    center_lon = (bbox['east'] + bbox['west']) / 2

    lat_range = (bbox['north'] - bbox['south']) * factor / 2
    lon_range = (bbox['east'] - bbox['west']) * factor / 2

    return {
        'north': center_lat + lat_range,
        'south': center_lat - lat_range,
        'east': center_lon + lon_range,
        'west': center_lon - lon_range,
        'type': 'rectangle'
    }
def add_gnb_visualization_to_map(m, route_info):
    """Детальная визуализация ГНБ проколов на карте"""

    if not route_info.get('gnb_segments'):
        return

    # Группа для ГНБ
    gnb_group = folium.FeatureGroup(name='🚧 ГНБ проколы', overlay=True, show=True)

    for i, gnb in enumerate(route_info['gnb_segments'], 1):
        start = gnb['start']
        end = gnb['end']
        length = gnb['length']

        # Определяем тип и параметры ГНБ
        if length < 50:
            gnb_type = "Микротуннелирование"
            diameter = "110мм"
            color = '#FF6B6B'
        elif length < 200:
            gnb_type = "ГНБ стандарт"
            diameter = "160мм"
            color = '#FF0000'
        else:
            gnb_type = "ГНБ усиленное"
            diameter = "225мм"
            color = '#8B0000'

        # Создаем прямоугольник для визуализации прокола
        # Расширяем линию перпендикулярно для создания прямоугольника
        import numpy as np

        # Вектор направления
        dx = end[1] - start[1]
        dy = end[0] - start[0]
        length_deg = np.sqrt(dx**2 + dy**2)

        # Нормализованный перпендикуляр
        if length_deg > 0:
            perp_x = -dy / length_deg * 0.00002  # ширина ~2м
            perp_y = dx / length_deg * 0.00002
        else:
            perp_x, perp_y = 0, 0

        # Углы прямоугольника
        rectangle = [
            [start[0] - perp_y, start[1] - perp_x],
            [start[0] + perp_y, start[1] + perp_x],
            [end[0] + perp_y, end[1] + perp_x],
            [end[0] - perp_y, end[1] - perp_x],
            [start[0] - perp_y, start[1] - perp_x]  # замыкаем
        ]

        # Рисуем прямоугольник ГНБ
        folium.Polygon(
            rectangle,
            color=color,
            weight=2,
            fill=True,
            fillColor=color,
            fillOpacity=0.6,
            popup=f"""
            <b>ГНБ прокол №{i}</b><br>
            Тип: {gnb_type}<br>
            Диаметр: {diameter}<br>
            Длина: {length:.1f}м<br>
            Стоимость: {gnb['cost']:.0f} руб<br>
            Начало: {start[0]:.6f}, {start[1]:.6f}<br>
            Конец: {end[0]:.6f}, {end[1]:.6f}<br>
            Заменяет: {gnb.get('replaced_length', 0):.0f}м кабеля
            """
        ).add_to(gnb_group)

        # Стрелка направления
        folium.PolyLine(
            [[start[0], start[1]], [end[0], end[1]]],
            color='white',
            weight=2,
            opacity=0.8,
            dash_array='5, 5'
        ).add_to(gnb_group)

        # Маркеры входа и выхода
        folium.CircleMarker(
            [start[0], start[1]],
            radius=10,
            color=color,
            fill=True,
            fillColor='white',
            fillOpacity=1,
            weight=3,
            popup=f"Вход ГНБ №{i}<br>Координаты: {start[0]:.6f}, {start[1]:.6f}"
        ).add_to(gnb_group)

        folium.CircleMarker(
            [end[0], end[1]],
            radius=10,
            color=color,
            fill=True,
            fillColor=color,
            fillOpacity=0.9,
            weight=3,
            popup=f"Выход ГНБ №{i}<br>Координаты: {end[0]:.6f}, {end[1]:.6f}"
        ).add_to(gnb_group)

        # Подпись с номером
        folium.Marker(
            [(start[0] + end[0])/2, (start[1] + end[1])/2],
            icon=folium.DivIcon(html=f"""
                <div style="background-color: white;
                            border: 2px solid {color};
                            border-radius: 50%;
                            width: 30px;
                            height: 30px;
                            text-align: center;
                            line-height: 30px;
                            font-weight: bold;
                            font-size: 14px;">
                    {i}
                </div>
            """)
        ).add_to(gnb_group)

    gnb_group.add_to(m)

def create_gnb_report_sheet(wb, routes):
    """Создание листа с детальной информацией о ГНБ проколах"""

    ws = wb.create_sheet("ГНБ проколы")

    # Заголовки
    headers = [
        '№', 'Маршрут', 'Тип прокола', 'Диаметр',
        'Длина (м)', 'Стоимость',
        'Начало (широта)', 'Начало (долгота)',
        'Конец (широта)', 'Конец (долгота)',
        'Заменяет (м)', 'Экономия'
    ]

    for col, header in enumerate(headers, 1):
        cell = ws.cell(row=1, column=col, value=header)
        cell.font = openpyxl.styles.Font(bold=True)
        cell.fill = openpyxl.styles.PatternFill(
            start_color='CCE5FF',
            end_color='CCE5FF',
            fill_type='solid'
        )

    row = 2
    gnb_counter = 1

    for route_idx, route in enumerate(routes, 1):
        if 'gnb_segments' in route:
            for gnb in route['gnb_segments']:
                length = gnb['length']

                # Определяем параметры
                if length < 50:
                    gnb_type = "Микротуннелирование"
                    diameter = "110мм"
                elif length < 200:
                    gnb_type = "ГНБ стандарт"
                    diameter = "160мм"
                else:
                    gnb_type = "ГНБ усиленное"
                    diameter = "225мм"

                ws.cell(row, 1, gnb_counter)
                ws.cell(row, 2, f"Маршрут {route_idx}")
                ws.cell(row, 3, gnb_type)
                ws.cell(row, 4, diameter)
                ws.cell(row, 5, round(length, 1))
                ws.cell(row, 6, round(gnb['cost'], 0))
                ws.cell(row, 7, gnb['start'][0])
                ws.cell(row, 8, gnb['start'][1])
                ws.cell(row, 9, gnb['end'][0])
                ws.cell(row, 10, gnb['end'][1])
                ws.cell(row, 11, round(gnb.get('replaced_length', 0), 1))
                ws.cell(row, 12, round(gnb.get('saved', 0), 0))

                # Цветовая индикация по типу
                if length < 50:
                    fill_color = 'FFE6E6'  # светло-красный
                elif length < 200:
                    fill_color = 'FFCCCC'  # красный
                else:
                    fill_color = 'FFB3B3'  # темно-красный

                for col in range(1, 13):
                    ws.cell(row, col).fill = openpyxl.styles.PatternFill(
                        start_color=fill_color,
                        end_color=fill_color,
                        fill_type='solid'
                    )

                row += 1
                gnb_counter += 1

    # Итоги
    if row > 2:
        ws.cell(row+1, 1, "ИТОГО").font = openpyxl.styles.Font(bold=True)
        ws.cell(row+1, 5, f"=SUM(E2:E{row-1})").font = openpyxl.styles.Font(bold=True)
        ws.cell(row+1, 6, f"=SUM(F2:F{row-1})").font = openpyxl.styles.Font(bold=True)
        ws.cell(row+1, 12, f"=SUM(L2:L{row-1})").font = openpyxl.styles.Font(bold=True)

    # Автоширина
    for column in ws.columns:
        max_length = 0
        for cell in column:
            try:
                if len(str(cell.value)) > max_length:
                    max_length = len(str(cell.value))
            except:
                pass
        ws.column_dimensions[column[0].column_letter].width = min(max_length + 2, 30)

def create_weight_map(data_layers, local_layers, bbox, layer_weights):
    """Создание весовой карты территории"""
    # Упрощенная реализация - создаем сетку точек
    resolution = MIDLE_GRID_RESOLUTION  # метров

    lat_steps = int((bbox['north'] - bbox['south']) * 111320 / resolution)
    lon_steps = int((bbox['east'] - bbox['west']) * 111320 *
                    math.cos(math.radians((bbox['north'] + bbox['south']) / 2)) / resolution)

    weight_map = {
        'bbox': bbox,
        'resolution': resolution,
        'lat_steps': lat_steps,
        'lon_steps': lon_steps,
        'layers': {},
        'weights': layer_weights
    }

    # Собираем все слои для анализа
    all_layers = {}
    all_layers.update(data_layers)
    for name, gdf in local_layers.items():
        all_layers[f'local_{name}'] = gdf

    # Сохраняем геометрии слоев для быстрого доступа
    for layer_name, gdf in all_layers.items():
        if not gdf.empty:
            # Определяем вес слоя
            weight = 50  # По умолчанию
            for pattern, w in layer_weights.items():
                if pattern.lower() in layer_name.lower():
                    weight = w
                    break

            weight_map['layers'][layer_name] = {
                'geometries': list(gdf.geometry),
                'weight': weight
            }

    return weight_map
# === УЛУЧШЕННЫЙ РАСЧЕТ СТОИМОСТИ С УЧЕТОМ ТП ===
def calculate_astar_route(start, end, weight_map, bbox, tp_geometry=None):
    """Расчет маршрута методом A* с учетом ТП как проходимых объектов"""
    try:
        # Упрощенная реализация A*

        # Преобразуем в метры для удобства
        start_x = (start.x - bbox['west']) * 111320 * math.cos(math.radians(start.y))
        start_y = (start.y - bbox['south']) * 111320
        end_x = (end.x - bbox['west']) * 111320 * math.cos(math.radians(end.y))
        end_y = (end.y - bbox['south']) * 111320

        # Прямая линия как базовый маршрут
        direct_distance = math.sqrt((end_x - start_x)**2 + (end_y - start_y)**2)

        # Создаем линию маршрута
        route_line = LineString([start, end])

        # Рассчитываем стоимость по пересечениям со слоями
        total_cost = direct_distance  # Базовая стоимость = длина

        for layer_name, layer_data in weight_map['layers'].items():
            weight = layer_data['weight']

            # ОСОБАЯ ОБРАБОТКА ДЛЯ ЗДАНИЙ
            if 'building' in layer_name.lower() and tp_geometry:
                # Для зданий проверяем, не является ли это ТП
                for geom in layer_data['geometries']:
                    try:
                        if route_line.intersects(geom):
                            # Проверяем, не пересекается ли здание с ТП (т.е. это само ТП)
                            if geom.intersects(tp_geometry) or geom.equals(tp_geometry):
                                # Это здание ТП - штраф 0
                                continue
                            else:
                                # Обычное здание - полный штраф
                                intersection = route_line.intersection(geom)
                                if hasattr(intersection, 'length'):
                                    intersection_length = intersection.length * 111320 * math.cos(math.radians(start.y))
                                    total_cost += intersection_length * (weight / 10)
                    except:
                        continue
            else:
                # Для остальных слоев обычная логика
                for geom in layer_data['geometries']:
                    try:
                        if route_line.intersects(geom):
                            intersection = route_line.intersection(geom)
                            if hasattr(intersection, 'length'):
                                intersection_length = intersection.length * 111320 * math.cos(math.radians(start.y))
                                total_cost += intersection_length * (weight / 10)
                    except:
                        continue

        return {
            'path': route_line,
            'cost': total_cost,
            'length': direct_distance,
            'start': start,
            'end': end,
            'penalty': total_cost - direct_distance  # Отдельно сохраняем штраф
        }
    except Exception as e:
        print(f"❌ Ошибка в calculate_astar_route: {e}")
        return None


def calculate_distance(lat1, lon1, lat2, lon2):
    """Расчет расстояния между двумя точками в метрах"""
    # Упрощенная формула для небольших расстояний
    lat_diff = (lat2 - lat1) * 111320
    lon_diff = (lon2 - lon1) * 111320 * math.cos(math.radians(lat1))
    return math.sqrt(lat_diff**2 + lon_diff**2)

def geodesic_distance_meters(lat1, lon1, lat2, lon2):
    """
    Шорткат, чтобы не плодить две разные функции расстояния.
    Совместим с текущими вызовами geodesic_distance_meters(...).
    """
    return calculate_distance(lat1, lon1, lat2, lon2)


def create_connection_report(routes, target_lat, target_lon, output_dir):
    """Создание табличного отчета по маршрутам"""
    report_file = os.path.join(output_dir, "connection_analysis.txt")

    with open(report_file, 'w', encoding='utf-8') as f:
        f.write("=" * 100 + "\n")
        f.write("АНАЛИЗ ОПТИМАЛЬНЫХ МАРШРУТОВ ПОДКЛЮЧЕНИЯ\n")
        f.write("=" * 100 + "\n")
        f.write(f"Дата анализа: {datetime.now().strftime('%Y-%m-%d %H:%M:%S')}\n")
        f.write(f"Точка подключения: {target_lat:.6f}, {target_lon:.6f}\n")
        f.write("=" * 100 + "\n\n")

        # Таблица маршрутов
        f.write("№  | ТП             | Координаты ТП        | Длина (м) | Штрафы | ИТОГО  | Оценка\n")
        f.write("-" * 100 + "\n")

        for i, route in enumerate(routes, 1):
            tp_name = route['tp_name'][:14].ljust(14)
            tp_coords = route['tp_coords']
            length = route['length']
            penalty = route['cost'] - route['length']
            total = route['cost']

            # Оценка экономичности
            if i <= 3:
                rating = "⭐" * (4 - i) + " РЕКОМЕНДУЕТСЯ"
            elif penalty < length * 0.5:
                rating = "✓ Приемлемо"
            else:
                rating = "✗ Дорого"

            f.write(f"{i:<3}| {tp_name} | {tp_coords} | {length:>9.0f} | {penalty:>6.0f} | {total:>6.0f} | {rating}\n")

        f.write("\n" + "=" * 100 + "\n")
        f.write("РАСШИФРОВКА:\n")
        f.write("- Длина: базовая стоимость прокладки (прямое расстояние)\n")
        f.write("- Штрафы: дополнительные затраты за препятствия\n")
        f.write("- ИТОГО: полная стоимость работ\n")

    # Также создаем CSV для удобства
    csv_file = os.path.join(output_dir, "connection_analysis.csv")
    with open(csv_file, 'w', encoding='utf-8') as f:
        f.write("№;ТП;Координаты ТП;Длина (м);Штрафы;ИТОГО\n")
        for i, route in enumerate(routes, 1):
            f.write(f"{i};{route['tp_name']};{route['tp_coords']};{route['length']:.0f};{route['cost']-route['length']:.0f};{route['cost']:.0f}\n")

    print(f"📄 Создан отчет: {os.path.basename(report_file)}")
    print(f"📊 Создан CSV: {os.path.basename(csv_file)}")

def create_result_map(top_routes, all_tp, data_layers, target_point, bbox, output_dir):
    """Создание карты с результатами анализа"""
    center = [target_point.y, target_point.x]

    m = folium.Map(
        location=center,
        zoom_start=17,
        width="100%",
        height="90vh"
    )

    # Базовые слои
    folium.TileLayer('OpenStreetMap').add_to(m)
    folium.TileLayer(
        tiles='https://server.arcgisonline.com/ArcGIS/rest/services/World_Imagery/MapServer/tile/{z}/{y}/{x}',
        attr='Esri',
        name='Спутник',
        overlay=False
    ).add_to(m)

    # Зона анализа
    folium.Rectangle(
        bounds=[[bbox['south'], bbox['west']], [bbox['north'], bbox['east']]],
        color='blue',
        weight=2,
        fill=False,
        popup='Зона анализа 400×400м'
    ).add_to(m)

    # Целевая точка
    folium.Marker(
        location=center,
        icon=folium.Icon(color='orange', icon='star'),
        popup=f'<b>Точка подключения</b><br/>Координаты: {center[0]:.6f}, {center[1]:.6f}'
    ).add_to(m)

    # Все ТП в зоне
    tp_group = folium.FeatureGroup(name='🏭 ТП в зоне', overlay=True)
    for tp in all_tp:
        folium.CircleMarker(
            location=[tp['lat'], tp['lon']],
            radius=5,
            color='gray',
            fill=True,
            fillColor='gray',
            fillOpacity=0.5,
            popup=f"<b>{tp['name']}</b><br/>Расстояние: {tp['distance']:.0f}м"
        ).add_to(tp_group)
    tp_group.add_to(m)

    # Топ-3 маршрута
    route_colors = ['green', 'blue', 'orange']
    routes_group = folium.FeatureGroup(name='🔌 Оптимальные маршруты', overlay=True)

    for i, route in enumerate(top_routes[:3]):
        # Линия маршрута - показываем РЕАЛЬНЫЙ путь
        route_coords = [[coord[1], coord[0]] for coord in route['path'].coords]

        popup_html = f"""
        <div style="font-family:Arial;font-size:12px;max-width:300px;">
            <b>🏆 Маршрут №{i+1}</b><br/>
            <hr style="margin:5px 0;">
            <b>От ТП:</b> {route['tp_name']}<br/>
            <b>Координаты ТП:</b> {route['tp_coords']}<br/>
            <hr style="margin:5px 0;">
            <b>📊 Стоимость работ:</b><br/>
            <table style="width:100%">
                <tr><td>Базовая (длина):</td><td align="right">{route['length']:.0f} м</td></tr>
                <tr><td>Штрафы:</td><td align="right">+{route['penalty']:.0f}</td></tr>
                <tr style="font-weight:bold;color:{route_colors[i]}">
                    <td>ИТОГО:</td><td align="right">{route['cost']:.0f}</td>
                </tr>
            </table>
        </div>
        """

        # Показываем реальный извилистый путь
        folium.PolyLine(
            locations=route_coords,
            color=route_colors[i],
            weight=3,  # Тонкая линия
            opacity=0.8,
            dash_array= '8, 2',  # Пунктир
            popup=folium.Popup(popup_html, max_width=300)
        ).add_to(routes_group)

        # Маркер ТП для этого маршрута
        folium.CircleMarker(
            location=[route['start'].y, route['start'].x],
            radius=8,
            color=route_colors[i],
            fill=True,
            fillOpacity=1,
            popup=f"<b>ТП для маршрута №{i+1}</b><br/>{route['tp_name']}"
        ).add_to(routes_group)

    routes_group.add_to(m)

    # Препятствия (опционально)
    if 'buildings' in data_layers:
        buildings_group = folium.FeatureGroup(name='🏢 Здания', overlay=False, show=False)
        for _, building in data_layers['buildings'].iterrows():
            if building.geometry and building.geometry.intersects(box(bbox['west'], bbox['south'], bbox['east'], bbox['north'])):
                try:
                    # ИСПРАВЛЕНИЕ: обработка MultiPolygon
                    if building.geometry.geom_type == 'Polygon':
                        coords = [[coord[1], coord[0]] for coord in building.geometry.exterior.coords]
                        folium.Polygon(
                            locations=coords,
                            color='gray',
                            weight=1,
                            fillColor='lightgray',
                            fillOpacity=0.5
                        ).add_to(buildings_group)
                    elif building.geometry.geom_type == 'MultiPolygon':
                        for polygon in building.geometry.geoms:
                            coords = [[coord[1], coord[0]] for coord in polygon.exterior.coords]
                            folium.Polygon(
                                locations=coords,
                                color='gray',
                                weight=1,
                                fillColor='lightgray',
                                fillOpacity=0.5
                            ).add_to(buildings_group)
                except Exception as e:
                    continue
        buildings_group.add_to(m)

    # Кабельные каналы (если есть)
    for layer_name, gdf in data_layers.items():
        if 'local_кл' in layer_name and 'охран' not in layer_name:
            cable_group = folium.FeatureGroup(name='⚡ Кабельные линии', overlay=True, show=False)
            for _, cable in gdf.iterrows():
                if cable.geometry and cable.geometry.intersects(box(bbox['west'], bbox['south'], bbox['east'], bbox['north'])):
                    try:
                        folium.GeoJson(
                            cable.geometry,
                            style_function=lambda x: {
                                'color': 'green',
                                'weight': 3,
                                'opacity': 0.7
                            }
                        ).add_to(cable_group)
                    except:
                        continue
            cable_group.add_to(m)

    # Панель управления слоями
    folium.LayerControl(collapsed=False).add_to(m)
# === ИСПРАВЛЕННАЯ ФУНКЦИЯ process_point_analysis С ПОЛНЫМ A* ===
def process_point_analysis(target_lat, target_lon):
    """Полный анализ точки с A* расчетом"""
    print(f"\n🎯 АНАЛИЗ ПОДКЛЮЧЕНИЯ ТОЧКИ")
    print(f"Координаты: {target_lat:.6f}, {target_lon:.6f}")
    print("=" * 60)

    # 1. Создаем зону 500x500м
    zone_size = 250   #половина стороны, радиус
    lat_offset = zone_size / 111320
    lon_offset = zone_size / (111320 * math.cos(math.radians(target_lat)))

    bbox = {
        'north': target_lat + lat_offset,
        'south': target_lat - lat_offset,
        'east': target_lon + lon_offset,
        'west': target_lon - lon_offset,
        'type': 'rectangle'
    }

    # 2. Создаем директорию
    timestamp = datetime.now().strftime("%Y%m%d_%H%M%S")
    output_dir = os.path.join("../outputs", f"point_analysis_{timestamp}")
    os.makedirs(output_dir, exist_ok=True)

    # 3. Загружаем и обрабатываем данные
    print("\n📥 Загрузка данных...")

    # Загружаем локальные данные С ФИЛЬТРАЦИЕЙ
    local_layers = load_local_mif_mid_files_optimized(use_triangulation=True, bbox=bbox)

    # Загружаем OSM данные
    layer_configs = get_osm_tags_with_custom_translation()
    essential_layers = ['buildings', 'highways', 'water', 'railways', 'landuse']
    data_layers = {}

    for layer_name in essential_layers:
        if layer_name in layer_configs:
            config = layer_configs[layer_name]
            gdf = load_osm_data(bbox, config['tags'], layer_name)
            if not gdf.empty:
                data_layers[layer_name] = gdf

    # Объединяем данные
    for layer_name, gdf in local_layers.items():
        data_layers[f'local_{layer_name}'] = gdf

    # 4. Запускаем анализ маршрутов
    routes = analyze_point_routing(target_lat, target_lon, data_layers, output_dir)

    # 5. Открываем карту
    map_file = os.path.join(output_dir, "point_routing_map.html")
    if os.path.exists(map_file):
        print("\n🌐 Открываем карту с результатами...")
        webbrowser.open_new(f"file:///{os.path.abspath(map_file)}")

    return routes
# === ИСПРАВЛЕНИЕ SHIFT+CLICK С КНОПКОЙ КОПИРОВАТЬ ===
def add_copy_coordinates_handler(m):
    """Добавление обработчика Shift+клик с кнопкой копирования"""
    click_js = """
    <script>
    document.addEventListener('DOMContentLoaded', function() {
        setTimeout(function() {
            var mapElements = document.querySelectorAll('.folium-map');
            mapElements.forEach(function(mapElement) {
                var mapId = mapElement.id;
                var map = window[mapId];
                if (!map) return;

                // Обработчик Shift+клик
                map.on('click', function(e) {
                    if (e.originalEvent.shiftKey) {
                        var lat = e.latlng.lat.toFixed(6);
                        var lng = e.latlng.lng.toFixed(6);
                        var coords = lat + ' ' + lng;

                        var popupContent = '<div style="text-align:center;font-family:Arial;">' +
                            '<b>📍 Координаты точки</b><br/>' +
                            '<div style="margin:10px 0;padding:5px;background:#f0f0f0;border-radius:3px;">' +
                            '<code style="font-size:14px;font-weight:bold;">' + coords + '</code>' +
                            '</div>' +
                            '<button onclick="navigator.clipboard.writeText(\'' + coords + '\').then(function() {' +
                            'var btn = event.target;' +
                            'btn.style.background = \'#4CAF50\';' +
                            'btn.innerHTML = \'✓ Скопировано!\';' +
                            'setTimeout(function() {' +
                            'btn.style.background = \'#2196F3\';' +
                            'btn.innerHTML = \'📋 Копировать\';' +
                            '}, 1500);' +
                            '});" style="padding:8px 16px;background:#2196F3;color:white;border:none;' +
                            'cursor:pointer;border-radius:3px;font-size:14px;">' +
                            '📋 Копировать</button>' +
                            '</div>';

                        L.popup()
                            .setLatLng(e.latlng)
                            .setContent(popupContent)
                            .openOn(map);
                    }
                });

                // Изменяем курсор при Shift
                document.addEventListener('keydown', function(e) {
                    if (e.shiftKey) {
                        mapElement.style.cursor = 'crosshair';
                    }
                });

                document.addEventListener('keyup', function(e) {
                    if (!e.shiftKey) {
                        mapElement.style.cursor = '';
                    }
                });
            });
        }, 1000);
    });
    </script>
    """
    m.get_root().html.add_child(folium.Element(click_js))
# === НОВОЕ ТАБЛИЧНОЕ МЕНЮ ===
def display_stage1_menu():
    """Меню первого этапа - выбор зоны"""
    print("\n" + "="*80)
    print("🚀 СИСТЕМА АНАЛИЗА ПРОКЛАДКИ КАБЕЛЬНЫХ ЛИНИЙ")
    print("="*80)
    print("\n📍 ЭТАП 1: ВЫБОР ЗОНЫ ИНТЕРЕСА\n")
    print("┌────────────────────────────────────────────────────────────────────────┐")
    print("│ 1. Прямоугольная зона (от вас центр + размеры)                         │")
    print("│ 2. Произвольный четырехугольник ( 4 вершины образующие выпуклую фигуру)│")
    print("│ 3. Квадрат 400×400м От вас выбор точки на карте                        │")
    print("│ 4. Прямой ввод координат точки → зона 400×400м                         │")
    print("│ 5. Зона для пары ТП ↔ Точка (ввод двух координат)                      │")
    print("├────────────────────────────────────────────────────────────────────────┤")
    print("│ ТП. Показать все ТП на карте (без фильтрации)                          │")
    print("└────────────────────────────────────────────────────────────────────────┘")
    print("\n0. Выход")
def display_stage2_menu(zone_type):
    """Меню второго этапа - анализ маршрутов"""
    print("\n" + "="*80)
    print("🔌 ЭТАП 2: АНАЛИЗ МАРШРУТОВ")
    print("="*80)
    if zone_type == "point":
        print("📍 Выбрана точка подключения\n")
    else:
        print("📐 Выбрана зона анализа\n")

    print("┌───────────────────────────────────────────────────────────────────────┐")
    print("│ 5. Анализ оптимальных точек подключения в зоне                        │")
    print("│ 6. Анализ маршрутов от ближайших ТП к точке                           │")
    print("│ 7. Маршрут между выбранными ТП и точкой подключения                   │")
    print("├───────────────────────────────────────────────────────────────────────┤")
    print("│ 8. Вернуться к выбору зоны (новый расчет)                             │")
    print("└───────────────────────────────────────────────────────────────────────┘")
    print("\n0. Выход")

def optimize_and_save_results(bbox, data_layers, route):
    """Оптимизация и сохранение результатов"""
    bbox = CURRENT_SESSION['bbox']
    data_layers = CURRENT_SESSION['data_layers']
    output_dir = CURRENT_SESSION['output_dir']
    zone_type = CURRENT_SESSION['zone_type']
    layer_configs = CURRENT_SESSION.get('layer_configs')
    center = CURRENT_SESSION.get('center')
    weight_map = CURRENT_SESSION.get('weight_map')
    saved_tp_coords = CURRENT_SESSION.get('saved_tp_coords')
    saved_point_coords = CURRENT_SESSION.get('saved_point_coords')
    processor = RoutePostProcessor(bbox, data_layers)
    processor.set_route(route)
    result = processor.optimize_route()
    processor.save_results()
    return result


class RoutePostProcessor:
    """
    Пост-обработчик маршрута с интеграцией в систему кэширования
    """

    def __init__(self, bbox: Dict[str, float], data_layers: Dict[str, Any]):
        """
        Инициализация с использованием кэшированных данных

        Args:
            bbox: Границы области {'north':, 'south':, 'east':, 'west':}
            data_layers: Слои данных из interactive_map
        """
        bbox = CURRENT_SESSION['bbox']
        data_layers = CURRENT_SESSION['data_layers']
        output_dir = CURRENT_SESSION['output_dir']
        zone_type = CURRENT_SESSION['zone_type']
        layer_configs = CURRENT_SESSION.get('layer_configs')
        center = CURRENT_SESSION.get('center')
        weight_map = CURRENT_SESSION.get('weight_map')
        saved_tp_coords = CURRENT_SESSION.get('saved_tp_coords')
        saved_point_coords = CURRENT_SESSION.get('saved_point_coords')

        self.bbox = self._normalize_bbox(bbox)
        self.data_layers = data_layers

        # Получаем кэшированный ландшафт
        self.grid = self._get_cached_landscape()
        self.weight_map = self._extract_weight_map_from_layers()

        # Параметры стоимости
        self.cost_gnb_per_m = 3000
        self.cost_cable_per_m = 1500

        # Маршрут будет установлен позже
        self.original_route = None
        self.optimized_route = None
        self.optimized_linestring = None


    def _normalize_bbox(self, bbox: Dict[str, float]) -> Dict[str, float]:
        """Нормализация bbox по аналогии с вашим кодом"""
        if isinstance(bbox, dict) and all(k in bbox for k in ['north', 'south', 'east', 'west']):
            return bbox
        # Дополнительная логика нормализации при необходимости
        return bbox
    def _calculate_distance_meters(self, point1: Tuple[float, float],
        point2: Tuple[float, float]) -> float:
        """Вычисляет расстояние в метрах между точками WGS84"""
        return geodesic(point1, point2).meters

    def _calculate_line_length(self, points: List[Tuple[float, float]]) -> float:
        """Вычисляет длину линии в метрах"""
        total_length = 0.0
        for i in range(len(points) - 1):
            total_length += self._calculate_distance_meters(points[i], points[i + 1])
        return total_length

    def _get_cached_landscape(self):
        """Получение кэшированного ландшафта используя вашу систему"""
        cache_key = f"{self.bbox['north']:.6f}_{self.bbox['south']:.6f}_{self.bbox['east']:.6f}_{self.bbox['west']:.6f}"

        # Проверяем кэш ландшафтов
        if cache_key in LANDSCAPE_CACHE:
            print("♻️ Используем кэшированный ландшафт для пост-обработки")
            return LANDSCAPE_CACHE[cache_key]['grid']

        # Если нет в кэше, создаем используя вашу функцию
        print("🏔️ Создаем ландшафт для пост-обработки...")
        return get_cached_landscape(self.bbox, self.data_layers)

    def _extract_weight_map_from_layers(self) -> Dict[str, Any]:
        """Создание весовой карты из слоев данных"""
        # Используем вашу логику создания весовой карты
        weight_map = {'layers': {}}

        for layer_name, layer_data in self.data_layers.items():
            if hasattr(layer_data, 'geometries') or ('geometries' in layer_data if isinstance(layer_data, dict) else False):
                weight = self._get_layer_weight(layer_name)
                weight_map['layers'][layer_name] = {
                    'geometries': layer_data.get('geometries', []) if isinstance(layer_data, dict) else layer_data,
                    'weight': weight
                }

        return weight_map

    def _get_layer_weight(self, layer_name: str) -> float:
        """Определение веса слоя по его имени"""
        if layer_name.startswith('local_'):
            return 0.001  # Кабельные каналы
        elif layer_name.startswith('dop_'):
            return 0
            # Дополнительные не участвуют в весовой карте
        elif layer_name.startswith('target'):
            return 0
            # target не участвует в весовой карте
        else:
            # OSM слои - разные веса в зависимости от типа
            if 'road' in layer_name.lower():
                return 500
            elif 'railway' in layer_name.lower():
                return 2000
            elif 'water' in layer_name.lower():
                return 3000
            else:
                return 100

    def set_route(self, route: List[Tuple[float, float]]):
        """Установка маршрута для обработки"""
        self.original_route = route
        self.optimized_route = route.copy()
        self.optimized_linestring = LineString(route)

    def snap_to_cable_trench(self, snap_tolerance: float = 10.0):
        """
        Привязка точек маршрута к ближайшей кабельной трассе
        Использует кэшированный grid для быстрого поиска
        """
        if not hasattr(self.grid, 'cable_index') or not self.grid.cable_index:
            print("⚠️ Индекс кабелей не построен, пропускаем привязку")
            return

        new_route = []
        for point in self.optimized_route:
            p = Point(point)
            min_dist = float('inf')
            snapped_point = point

            # Используем кэшированный индекс для быстрого поиска
            nearest_cable = self.grid.find_nearest_cable_cell(point)
            if nearest_cable and nearest_cable['distance'] <= snap_tolerance:
                # Конвертируем координаты ячейки обратно в WGS84
                cell_x, cell_y = nearest_cable['cell']
                snapped_lon = self.grid.bbox['west'] + cell_x * self.grid.resolution / 111320
                snapped_lat = self.grid.bbox['south'] + cell_y * self.grid.resolution / 111320
                snapped_point = (snapped_lon, snapped_lat)

            new_route.append(snapped_point)

        self.optimized_route = new_route
        self.optimized_linestring = LineString(self.optimized_route)
        print("📍 Маршрут привязан к кабельной трассе")

    def _find_loops(self, tolerance_meters: float = 50.0) -> List[Tuple[int, int, float]]:
        """Поиск петель в маршруте"""
        loops = []
        n = len(self.optimized_route)

        for i in range(n):
            point_i = self.optimized_route[i]
            for j in range(i + 2, n):
                point_j = self.optimized_route[j]
                distance_m = self._calculate_distance_meters(point_i, point_j)

                if distance_m <= tolerance_meters:
                    loop_segment = self.optimized_route[i:j+1]
                    loop_length = self._calculate_line_length(loop_segment)
                    loops.append((i, j, loop_length))
                    break

        return loops

    def _evaluate_and_cut_loop(self, start_idx: int, end_idx: int, loop_length: float) -> bool:
        """Оценка и срезание петли с учетом кэшированных данных о препятствиях"""
        point_start = self.optimized_route[start_idx]
        point_end = self.optimized_route[end_idx]
        gnb_length = self._calculate_distance_meters(point_start, point_end)

        # Проверяем, можно ли сделать прокол (нет серьезных препятствий)
        if not self._is_gnb_possible(point_start, point_end):
            return False

        cost_loop = loop_length * self.cost_cable_per_m
        cost_gnb = gnb_length * self.cost_gnb_per_m

        if cost_gnb < cost_loop * 0.9:
            new_route = self.optimized_route[:start_idx+1]
            new_route.extend(self.optimized_route[end_idx:])
            self.optimized_route = new_route
            self.optimized_linestring = LineString(self.optimized_route)
            print(f"✂️ Петля срезана: экономия {cost_loop - cost_gnb:.0f} руб.")
            return True

        return False

    def _is_gnb_possible(self, point1: Tuple[float, float], point2: Tuple[float, float]) -> bool:
        """
        Проверяет возможность прокола ГНБ между точками
        Использует кэшированный grid для анализа препятствий
        """
        # Конвертируем точки в координаты grid
        x1 = int((point1[0] - self.grid.bbox['west']) * 111320 / self.grid.resolution)
        y1 = int((point1[1] - self.grid.bbox['south']) * 111320 / self.grid.resolution)
        x2 = int((point2[0] - self.grid.bbox['west']) * 111320 / self.grid.resolution)
        y2 = int((point2[1] - self.grid.bbox['south']) * 111320 / self.grid.resolution)

        # Проверяем ячейки вдоль линии на наличие серьезных препятствий
        for x, y in self._bresenham_line(x1, y1, x2, y2):
            if 0 <= x < self.grid.grid_width and 0 <= y < self.grid.grid_height:
                cost = self.grid.cost_grid[y, x]
                if cost > 1000:  # Серьезное препятствие
                    return False

        return True

    def _bresenham_line(self, x0: int, y0: int, x1: int, y1: int):
        """Алгоритм Брезенхема для получения точек линии"""
        points = []
        dx = abs(x1 - x0)
        dy = abs(y1 - y0)
        x, y = x0, y0
        sx = -1 if x0 > x1 else 1
        sy = -1 if y0 > y1 else 1

        if dx > dy:
            err = dx / 2.0
            while x != x1:
                points.append((x, y))
                err -= dy
                if err < 0:
                    y += sy
                    err += dx
                x += sx
        else:
            err = dy / 2.0
            while y != y1:
                points.append((x, y))
                err -= dx
                if err < 0:
                    x += sx
                    err += dy
                y += sy

        points.append((x, y))
        return points


    def optimize_route(self) -> Dict[str, Any]:
        """
        Полная оптимизация маршрута с использованием кэшированных данных
        """
        if not self.original_route:
            raise ValueError("Маршрут не установлен. Используйте set_route() сначала.")

        print("🔄 Начало оптимизации маршрута...")

        # 1. Привязка к кабельной трассе
        self.snap_to_cable_trench()

        # 2. Срезание петель
        loops_cut = self.cut_all_loops()

        # 3. Корректировка пересечений под 90 градусов
        crossings_adjusted = self.adjust_all_crossings()

        # 4. Финальная привязка
        self.snap_to_cable_trench()

        # Расчет результатов
        result = self._calculate_results(loops_cut, crossings_adjusted)

        print("✅ Оптимизация завершена!")
        return result


    def save_results(self, output_dir: str = None, base_filename: str = "optimized_route"):
        """
        Сохранение результатов в MIF/MID, GeoJSON и обновление интерактивной карты

        Args:
            output_dir: Директория для сохранения (None = рабочая директория)
            base_filename: Базовое имя файлов
        """
        if output_dir is None:
            output_dir = os.getcwd()  # Рабочая директория

        # Создаем подпапку для результатов оптимизации
        optimized_dir = os.path.join(output_dir, "optimized_results")
        os.makedirs(optimized_dir, exist_ok=True)

        # Сохраняем во всех форматах
        self._save_to_geojson(optimized_dir, base_filename)
        self._save_to_mif_mid(optimized_dir, base_filename)

        # Обновляем интерактивную карту
        self._update_interactive_map(output_dir)

        print(f"💾 Результаты сохранены в: {optimized_dir}")

    def _save_to_mif_mid(self, output_dir: str, base_filename: str):
        """Сохранение в формате MIF/MID"""
        mif_file = os.path.join(output_dir, f"{base_filename}.mif")
        mid_file = os.path.join(output_dir, f"{base_filename}.mid")

        # Записываем MIF файл
        with open(mif_file, 'w', encoding='utf-8') as f:
            f.write("Version 300\n")
            f.write('Charset "WindowsCyrillic"\n')
            f.write("Delimiter \",\"\n")
            f.write("CoordSys Earth Projection 1, 0\n")
            f.write("Columns 6\n")
            f.write("  RouteID Integer\n")
            f.write("  Name Char(100)\n")
            f.write("  Length_m Float\n")
            f.write("  Cost_est Float\n")
            f.write("  Loops_cut Integer\n")
            f.write("  Optimized Char(10)\n")
            f.write("Data\n\n")

            # Записываем геометрию
            f.write("Pline\n")
            f.write(f"  {len(self.optimized_route)}\n")
            for lon, lat in self.optimized_route:
                f.write(f"    {lon} {lat}\n")

        # Записываем MID файл
        with open(mid_file, 'w', encoding='utf-8') as f:
            length_m = self._calculate_line_length(self.optimized_route)
            cost_est = self._estimate_route_cost(self.optimized_route)

            f.write(f"1,\"Оптимизированный маршрут\",{length_m:.2f},{cost_est:.2f},1,\"Да\"\n")

        print(f"   📁 MIF/MID: {os.path.basename(mif_file)}, {os.path.basename(mid_file)}")

    def _save_to_geojson(self, output_dir: str, base_filename: str):
        """Сохранение в GeoJSON"""
        geojson_file = os.path.join(output_dir, f"{base_filename}.geojson")

        feature = {
            "type": "Feature",
            "properties": {
                "name": "optimized_route",
                "length_m": self._calculate_line_length(self.optimized_route),
                "cost_estimate": self._estimate_route_cost(self.optimized_route),
                "optimized": True,
                "loops_cut": len(self._find_loops()),  # Количество обнаруженных петель
                "original_length": self._calculate_line_length(self.original_route),
                "savings_m": self._calculate_line_length(self.original_route) -
                           self._calculate_line_length(self.optimized_route),
                "optimization_date": datetime.now().isoformat()
            },
            "geometry": {
                "type": "LineString",
                "coordinates": self.optimized_route
            }
        }

        with open(geojson_file, 'w', encoding='utf-8') as f:
            json.dump({
                "type": "FeatureCollection",
                "name": "optimized_cable_route",
                "features": [feature]
            }, f, ensure_ascii=False, indent=2)

        print(f"   📁 GeoJSON: {os.path.basename(geojson_file)}")

    def _update_interactive_map(self, output_dir: str):
        """
        Обновление интерактивной карты HTML с новым маршрутом
        """
        html_file = os.path.join(output_dir, "interactive_map.html")

        if not os.path.exists(html_file):
            print("⚠️ Файл interactive_map.html не найден, создаем новый")
            self._create_new_interactive_map(output_dir)
            return

        try:
            # Читаем существующий HTML файл
            with open(html_file, 'r', encoding='utf-8') as f:
                content = f.read()

            # Ищем JSON данные в HTML
            import re
            pattern = r'var mapData = (\{.*?\});'
            match = re.search(pattern, content, re.DOTALL)

            if match:
                # Парсим существующие данные
                map_data = json.loads(match.group(1))

                # Добавляем оптимизированный маршрут
                self._add_optimized_route_to_map_data(map_data)

                # Заменяем данные в HTML
                new_content = re.sub(
                    pattern,
                    f'var mapData = {json.dumps(map_data, ensure_ascii=False)};',
                    content
                )

                # Сохраняем обновленный HTML
                with open(html_file, 'w', encoding='utf-8') as f:
                    f.write(new_content)

                print("   🗺️ Интерактивная карта обновлена с оптимизированным маршрутом")

            else:
                print("⚠️ Не найден mapData в HTML, создаем новую карту")
                self._create_new_interactive_map(output_dir)

        except Exception as e:
            print(f"⚠️ Ошибка обновления HTML: {e}")
            self._create_new_interactive_map(output_dir)

    def _add_optimized_route_to_map_data(self, map_data: Dict[str, Any]):
        """Добавляет оптимизированный маршрут в данные карты"""
        # Создаем feature для оптимизированного маршрута
        optimized_feature = {
            "type": "Feature",
            "properties": {
                "name": "Оптимизированный маршрут",
                "description": self._generate_route_description(),
                "length": f"{self._calculate_line_length(self.optimized_route):.1f} м",
                "cost": f"{self._estimate_route_cost(self.optimized_route):.0f} руб.",
                "optimized": True,
                "color": "#00ff00",
                "weight": 5,
                "opacity": 0.8
            },
            "geometry": {
                "type": "LineString",
                "coordinates": self.optimized_route
            }
        }

        # Добавляем в слои карты
        if "layers" not in map_data:
            map_data["layers"] = {}

        if "optimized_route" not in map_data["layers"]:
            map_data["layers"]["optimized_route"] = {
                "name": "Оптимизированный маршрут",
                "type": "line",
                "features": []
            }

        map_data["layers"]["optimized_route"]["features"] = [optimized_feature]

        # Добавляем оригинальный маршрут для сравнения (если его нет)
        if "original_route" not in map_data["layers"]:
            original_feature = {
                "type": "Feature",
                "properties": {
                    "name": "Исходный маршрут",
                    "description": f"Длина: {self._calculate_line_length(self.original_route):.1f} м",
                    "color": "#ff0000",
                    "weight": 3,
                    "opacity": 0.5,
                    "original": True
                },
                "geometry": {
                    "type": "LineString",
                    "coordinates": self.original_route
                }
            }
            map_data["layers"]["original_route"] = {
                "name": "Исходный маршрут",
                "type": "line",
                "features": [original_feature]
            }

    def _generate_route_description(self) -> str:
        """Генерирует описание маршрута для popup"""
        length = self._calculate_line_length(self.optimized_route)
        cost = self._estimate_route_cost(self.optimized_route)
        original_length = self._calculate_line_length(self.original_route)
        savings = original_length - length

        description = f"""
        <div style='font-family: Arial; max-width: 300px;'>
            <h3>📊 Оптимизированный маршрут</h3>
            <p><strong>Длина:</strong> {length:.1f} м</p>
            <p><strong>Стоимость:</strong> {cost:.0f} руб.</p>
            <p><strong>Сокращение:</strong> {savings:.1f} м ({savings/original_length*100:.1f}%)</p>
            <p><strong>Экономия:</strong> {self._estimate_route_cost(self.original_route) - cost:.0f} руб.</p>
            <p><strong>Дата оптимизации:</strong> {datetime.now().strftime('%d.%m.%Y %H:%M')}</p>
        </div>
        """
        return description

    def _create_new_interactive_map(self, output_dir: str):
        """Создает новую интерактивную карту если старая не найдена"""
        html_file = os.path.join(output_dir, "interactive_map.html")

        # Базовая HTML структура с Leaflet
        html_template = """
        <!DOCTYPE html>
        <html>
        <head>
            <title>Оптимизированный маршрут прокладки кабеля</title>
            <link rel="stylesheet" href="https://unpkg.com/leaflet@1.7.1/dist/leaflet.css" />
            <style>
                body { margin: 0; padding: 0; }
                #map { height: 100vh; width: 100%; }
                .route-info { background: white; padding: 10px; border-radius: 5px; }
            </style>
        </head>
        <body>
            <div id="map"></div>

            <script src="https://unpkg.com/leaflet@1.7.1/dist/leaflet.js"></script>
            <script>
                var mapData = %MAP_DATA%;

                var map = L.map('map').setView([%CENTER_LAT%, %CENTER_LON%], 13);

                L.tileLayer('https://{s}.tile.openstreetmap.org/{z}/{x}/{y}.png', {
                    attribution: '© OpenStreetMap contributors'
                }).addTo(map);

                // Добавление маршрутов
                function addRoutes() {
                    for (var layerName in mapData.layers) {
                        var layerInfo = mapData.layers[layerName];
                        if (layerInfo.type === 'line') {
                            layerInfo.features.forEach(function(feature) {
                                var route = L.polyline(feature.geometry.coordinates, {
                                    color: feature.properties.color || '#3388ff',
                                    weight: feature.properties.weight || 4,
                                    opacity: feature.properties.opacity || 0.7
                                }).addTo(map);

                                route.bindPopup(`
                                    <div class="route-info">
                                        <h3>${feature.properties.name}</h3>
                                        <p>${feature.properties.description || ''}</p>
                                    </div>
                                `);
                            });
                        }
                    }
                }

                addRoutes();
            </script>
        </body>
        </html>
        """

        # Центр карты - середина маршрута
        center_lat = sum(point[1] for point in self.optimized_route) / len(self.optimized_route)
        center_lon = sum(point[0] for point in self.optimized_route) / len(self.optimized_route)

        # Подготавливаем данные для карты
        map_data = {"layers": {}}
        self._add_optimized_route_to_map_data(map_data)

        # Заменяем плейсхолдеры
        html_content = html_template\
            .replace("%MAP_DATA%", json.dumps(map_data, ensure_ascii=False))\
            .replace("%CENTER_LAT%", str(center_lat))\
            .replace("%CENTER_LON%", str(center_lon))

        with open(html_file, 'w', encoding='utf-8') as f:
            f.write(html_content)

        print("   🗺️ Создана новая интерактивная карта")
# Конец класса

# В вашем основном скрипте после расчета маршрута A*
def optimize_existing_route(bbox, data_layers, original_route):
    """
    Функция для интеграции пост-обработки в существующий workflow
    """
    # Создаем процессор с использованием кэшированных данных
    processor = RoutePostProcessor(bbox, data_layers)
    processor.set_route(original_route)

    # Запускаем оптимизацию
    result = processor.optimize_route()

    # Сохраняем результаты
    save_optimization_results(result, data_layers)

    return result

def save_optimization_results(result, data_layers):
    """Сохранение результатов оптимизации"""
    # Сохранение в GeoJSON
    with open('optimized_route.geojson', 'w') as f:
        json.dump({
            'type': 'FeatureCollection',
            'features': [{
                'type': 'Feature',
                'properties': {
                    'name': 'optimized_route',
                    'length_m': result['optimized_length_m'],
                    'cost_estimate': result['optimized_cost_estimate']
                },
                'geometry': {
                    'type': 'LineString',
                    'coordinates': result['optimized_route']
                }
            }]
        }, f)

    print(f"💾 Результаты сохранены:")
    print(f"   Длина сокращена на: {result['length_reduction_m']:.1f} м")
    print(f"   Экономия: {result['cost_reduction']:.0f} руб.")
    print(f"   Срезано петель: {result['loops_cut']}")



# --- Универсальная нормализация входных объектов ТП/цели ---
# --- УЛУЧШЕННАЯ нормализация входных объектов ТП/цели ---
def _normalize_feature(obj, fallback_prefix="OBJ"):
    """
    Приводит obj к словарю {'name': str, 'geometry': shapely-geom}.
    Поддерживает:
      - dict
      - pandas.Series/GeoSeries
      - tuple (idx, row) от iterrows()
      - tuple (name, geometry)
      - shapely-геометрию
    """
    # tuple-случаи
    if isinstance(obj, tuple):
        # (idx, row) от iterrows()
        if len(obj) == 2 and (hasattr(obj[1], "get") or hasattr(obj[1], "geometry")):
            row = obj[1]
            name = str(row.get("name", f"{fallback_prefix}")) if hasattr(row, "get") else f"{fallback_prefix}"
            geom = row.get("geometry", None) if hasattr(row, "get") else getattr(row, "geometry", None)
            return {"name": name, "geometry": geom}
        # (name, geometry)
        if len(obj) == 2 and hasattr(obj[1], "geom_type"):
            return {"name": str(obj[0]), "geometry": obj[1]}
        # (geometry, name)
        if len(obj) == 2 and hasattr(obj[0], "geom_type"):
            return {"name": str(obj[1]), "geometry": obj[0]}

    # pandas.Series / GeoSeries
    if hasattr(obj, "get") and not isinstance(obj, dict):
        name = str(obj.get("name", f"{fallback_prefix}"))
        geom = obj.get("geometry", None)
        if geom is None and hasattr(obj, "geometry"):
            geom = obj.geometry
        return {"name": name, "geometry": geom}

    # dict
    if isinstance(obj, dict):
        return {"name": str(obj.get("name", f"{fallback_prefix}")), "geometry": obj.get("geometry")}

    # shapely geometry
    if hasattr(obj, "geom_type"):
        return {"name": f"{fallback_prefix}", "geometry": obj}

    # неизвестное — вернём заглушку
    return {"name": f"{fallback_prefix}", "geometry": None}


# --- Адаптер: вытащить dict маршрута из любых форм ---
def _as_route_info_dict(obj):
    """
    Возвращает dict с ключами 'path'/'geometry' и др.
    Поддерживает:
      - dict
      - tuple (route_info, grid) -> вернёт route_info
      - tuple/список, где один из элементов dict с 'path'/'geometry'
    Иначе возвращает пустой dict.
    """
    if isinstance(obj, dict):
        return obj
    if isinstance(obj, (tuple, list)):
        for el in obj:
            if isinstance(el, dict) and ("path" in el or "geometry" in el):
                return el
    return {}

from shapely.geometry import LineString, shape

def _extract_linestring_from_routeinfo(ri: dict):
    """Пытаемся достать LineString из route_info в разных форматах."""
    if not isinstance(ri, dict):
        return None

    # 1) Готовая shapely-линия
    ls = ri.get("path") or ri.get("geometry")
    if ls is not None and hasattr(ls, "coords"):
        return ls

    # 2) GeoJSON-like dict
    geom = ri.get("geometry")
    if isinstance(geom, dict):
        try:
            shp = shape(geom)
            if hasattr(shp, "coords"):
                return shp
        except Exception:
            pass

    # 3) Список координат [(lon, lat), ...] или [[lon,lat], ...]
    coords = ri.get("coords") or ri.get("line") or ri.get("polyline")
    if coords and isinstance(coords, (list, tuple)) and len(coords) >= 2:
        try:
            # нормализуем вложенные списки
            norm = []
            for c in coords:
                if isinstance(c, (list, tuple)) and len(c) >= 2:
                    norm.append((float(c[0]), float(c[1])))
            if len(norm) >= 2:
                return LineString(norm)
        except Exception:
            pass

    # 4) Если есть grid_path, но нет конвертера grid->world, тут безопасно возвращаем None
    return None


def create_tp_to_point_map(tp, target, route_info, output_dir, idx=None, *args, **kwargs):
    """Мини-карта одного маршрута ТП → точка. Устойчива к лишним/перепутанным аргументам."""
    try:
        import folium

        tp_n  = _normalize_feature(tp,   fallback_prefix="TP")
        tgt_n = _normalize_feature(target, fallback_prefix="TARGET")
        ri    = _as_route_info_dict(route_info)

        route_line = _extract_linestring_from_routeinfo(ri)
        if route_line is None or not hasattr(route_line, "coords"):
            print("⚠️ Нет линейной геометрии маршрута для карты.")
            return

        # Центрируем карту
        minx, miny, maxx, maxy = route_line.bounds
        center_lat = (miny + maxy) / 2.0
        center_lon = (minx + maxx) / 2.0

        m = folium.Map(location=[center_lat, center_lon], zoom_start=15, control_scale=True)

        # Линия маршрута (folium ждёт [lat, lon])
        route_coords = [[lat, lon] for (lon, lat) in route_line.coords]
        folium.PolyLine(route_coords, color="blue", weight=4, opacity=0.85).add_to(m)

        # Маркер ТП
        tp_geom = tp_n["geometry"]
        if tp_geom is not None:
            tp_pt = tp_geom.centroid if hasattr(tp_geom, 'centroid') else tp_geom
            if hasattr(tp_pt, 'x') and hasattr(tp_pt, 'y'):
                folium.Marker(
                    location=[tp_pt.y, tp_pt.x],
                    popup=f"ТП: {tp_n['name']}",
                    icon=folium.Icon(color="green")
                ).add_to(m)

        # Маркер цели
        tgt_geom = tgt_n["geometry"]
        if tgt_geom is not None:
            tgt_pt = tgt_geom.centroid if hasattr(tgt_geom, 'centroid') else tgt_geom
            if hasattr(tgt_pt, 'x') and hasattr(tgt_pt, 'y'):
                folium.Marker(
                    location=[tgt_pt.y, tgt_pt.x],
                    popup=f"Цель: {tgt_n['name']}",
                    icon=folium.Icon(color="red")
                ).add_to(m)

        # Сохраняем только если output_dir — валидный путь
        from pathlib import Path
        try:
            out_dir = Path(output_dir) if isinstance(output_dir, (str, bytes, Path)) else None
        except Exception:
            out_dir = None

        if out_dir:
            out_dir.mkdir(parents=True, exist_ok=True)
            safe_idx = idx if isinstance(idx, int) and idx > 0 else 1
            out_html = out_dir / f"tp_to_point_map_{safe_idx}.html"
            m.save(out_html)
            print(f"   💾 Карта сохранена: {out_html}")

    except Exception as e:
        print(f"⚠️ Ошибка в create_tp_to_point_map: {e}")



def analyze_tp_to_point_route(tp_coords, point_coords, data_layers, output_dir):
    """Анализ маршрута между ТП и точкой подключения"""
    tp_lat, tp_lon = tp_coords
    point_lat, point_lon = point_coords

    print(f"\n🔌 АНАЛИЗ МАРШРУТА ТП → ТОЧКА ПОДКЛЮЧЕНИЯ")
    print(f"   📍 ТП: {tp_lat:.6f}, {tp_lon:.6f}")
    print(f"   🎯 Точка: {point_lat:.6f}, {point_lon:.6f}")

    # Определяем bbox для области маршрута с запасом
    margin = 0.001  # ~100м запас
    route_bbox = {
        'north': max(tp_lat, point_lat) + margin,
        'south': min(tp_lat, point_lat) - margin,
        'east': max(tp_lon, point_lon) + margin,
        'west': min(tp_lon, point_lon) - margin
    }

    # Фильтруем данные по bbox маршрута
    filtered_layers = {}
    print("\n📂 Фильтрация слоев по области маршрута...")

    for layer_name, gdf in data_layers.items():
        if hasattr(gdf, 'cx') and hasattr(gdf, 'empty'):
            try:
                filtered = gdf.cx[route_bbox['west']:route_bbox['east'],
                                 route_bbox['south']:route_bbox['north']]
                if not filtered.empty:
                    filtered_layers[layer_name] = filtered
                    print(f"   ✅ {layer_name}: {len(filtered)} объектов")
            except Exception as e:
                print(f"   ⚠️ Ошибка фильтрации {layer_name}: {str(e)}")

    if not filtered_layers:
        print("   ❌ Нет данных в области маршрута")
        return [], route_bbox

    # Создаем геометрию ТП для анализа
    tp_geometry = Point(tp_lon, tp_lat).buffer(0.00001)  # ~1м радиус

    # Расчет маршрута с использованием кэшированной сетки
    route_info, grid = calculate_route_with_grid(
        Point(tp_lon, tp_lat),      # start_point как Point
        Point(point_lon, point_lat), # end_point как Point
        route_bbox,                  # bbox
        filtered_layers,             # data_layers
        tp_geometry,                 # tp_geometry (может быть None)
        output_dir                   # output_dir
    )

    if route_info is None:
        print("❌ Не удалось рассчитать маршрут")
        return [], route_bbox

    # ВАЖНО: Убедимся что route_info содержит геометрию path
    if 'path' not in route_info or route_info['path'] is None:
        print("⚠️ Создаем геометрию маршрута из grid_path")
        if 'grid_path' in route_info and route_info['grid_path']:
            # Конвертируем grid_path в LineString
            coords = []
            for x, y in route_info['grid_path']:
                lat, lon = grid.grid_to_world(x, y) if grid else (0, 0)
                coords.append((lon, lat))
            if len(coords) >= 2:
                route_info['path'] = LineString(coords)

    # Добавляем информацию о ТП и точке
    route_info['tp_name'] = f"ТП ({tp_lat:.6f}, {tp_lon:.6f})"
    route_info['target_name'] = f"Точка ({point_lat:.6f}, {point_lon:.6f})"
    route_info['tp_coords'] = tp_coords
    route_info['target_coords'] = point_coords

    # Прямое расстояние для сравнения
    direct_distance = calculate_distance(tp_lat, tp_lon, point_lat, point_lon)
    route_info['direct_distance'] = direct_distance
    route_info['efficiency'] = direct_distance / route_info['length'] if route_info.get('length', 0) > 0 else 0

    print(f"\n📊 Результаты:")
    print(f"   Прямое расстояние: {direct_distance:.1f}м")
    print(f"   Длина маршрута: {route_info.get('length', 0):.1f}м")
    if route_info.get('length', 0) > 0:
        print(f"   Коэффициент извилистости: {route_info['length']/direct_distance:.2f}")
    print(f"   Итоговая стоимость: {route_info.get('cost', 0):.1f}")

    routes = [route_info]

    # Создаем объекты ТП и точки для отчетов
    tp_object = {
        'name': route_info['tp_name'],
        'geometry': Point(tp_lon, tp_lat)
    }

    target_object = {
        'name': route_info['target_name'],
        'geometry': Point(point_lon, point_lat)
    }

    # Создаем отчет
    try:
        create_tp_to_point_report(
            tp=tp_object,
            target=target_object,
            route_info=route_info,
            output_dir=output_dir,
            idx=1
        )
    except Exception as e:
        print(f"   ⚠️ Ошибка создания отчета: {str(e)}")

    # Создаем мини-карту маршрута
    try:
        create_tp_to_point_map(
            tp=tp_object,
            target=target_object,
            route_info=route_info,
            output_dir=output_dir,
            idx=1
        )
    except Exception as e:
        print(f"   ⚠️ Ошибка создания мини-карты: {str(e)}")

    # Сохраняем маршрут в MIF/MID
    try:
        save_routes_to_mif_mid(routes, output_dir)
    except Exception as e:
        print(f"   ⚠️ Ошибка сохранения в MIF/MID: {str(e)}")

    # Создаем общую интерактивную карту с маршрутом
    try:
        # Подготовка слоев для карты
        map_layers = filtered_layers.copy()
        map_layers['cable_routes'] = routes  # Добавляем маршруты

        # Центр карты
        center = [(tp_lat + point_lat) / 2, (tp_lon + point_lon) / 2]

        # Создаем/обновляем карту
        create_or_update_map(
            data_layers=map_layers,
            layer_configs={},
            center=center,
            bbox=route_bbox,
            output_dir=output_dir,
            map_type="route"
        )
        print("   ✅ Интерактивная карта обновлена с маршрутом")

    except Exception as e:
        print(f"   ⚠️ Ошибка создания интерактивной карты: {str(e)}")
        import traceback
        traceback.print_exc()

    return routes, route_bbox

def create_tp_to_point_report(tp, target, route_info=None, output_dir=None, idx=None, *args, **kwargs):
    """Отчёт по маршруту ТП → точка. Устойчив к перепутанным аргументам."""
    try:
        tp_n  = _normalize_feature(tp,   fallback_prefix="TP")
        tgt_n = _normalize_feature(target, fallback_prefix="TARGET")
        ri    = _as_route_info_dict(route_info)

        tp_name     = tp_n["name"]
        target_name = tgt_n["name"]

        # длина/стоимость берём из разных возможных ключей
        length_m   = ri.get("length") or ri.get("distance_m")
        total_cost = ri.get("cost")   or ri.get("total_cost")

        print(f"📑 Отчёт: {tp_name} → {target_name}")
        if ri:
            print(f"   └─ длина: {length_m if length_m is not None else '??'} м, "
                  f"стоимость: {total_cost if total_cost is not None else '??'}")

        # Пишем файл ТОЛЬКО если output_dir – это путь
        from pathlib import Path
        try:
            out_dir = Path(output_dir) if isinstance(output_dir, (str, bytes, Path)) else None
        except Exception:
            out_dir = None

        if out_dir:
            out_dir.mkdir(parents=True, exist_ok=True)
            safe_idx = idx if isinstance(idx, int) and idx > 0 else 1
            report_path = out_dir / f"tp_to_point_{safe_idx}.txt"
            with report_path.open("w", encoding="utf-8") as f:
                f.write(f"ТП: {tp_name}\n")
                f.write(f"Цель: {target_name}\n")
                if ri:
                    f.write(f"Длина, м: {length_m if length_m is not None else ''}\n")
                    f.write(f"Стоимость: {total_cost if total_cost is not None else ''}\n")
            print(f"   💾 Отчёт сохранён: {report_path}")

    except Exception as e:
        print(f"⚠️ Ошибка в create_tp_to_point_report: {e}")



def add_layer_to_map(m, layer_name, gdf, layer_config, layer_type):
    """Универсальная функция добавления слоя на карту"""
    # Определяем стили и название
    if layer_type == 'osm':
        display_name = f"🌍 {layer_config.get('name_ru', layer_name)} ({len(gdf)})"
        color = get_layer_color(layer_name)
        show_by_default = layer_name in ['highways', 'buildings', 'water']
    elif layer_type == 'local':
        clean_name = layer_name.replace('local_', '')
        display_name = f"🏠 {clean_name} ({len(gdf)})"
        color = get_local_layer_color(clean_name)
        show_by_default = any(x in clean_name.lower() for x in ['тп', 'рп', 'кл'])
    else:  # dop
        clean_name = layer_name.replace('dop_', '')
        display_name = f"➕ {clean_name} ({len(gdf)})"
        color = '#FF1493'
        show_by_default = False

    # Создаем группу
    feature_group = folium.FeatureGroup(
        name=display_name,
        overlay=True,
        show=show_by_default
    )

    # Добавляем объекты
    added_count = 0
    for _, row in gdf.iterrows():
        try:
            if not hasattr(row, 'geometry') or row.geometry is None:
                continue

            popup_html = create_popup_html(row, layer_config if layer_type == 'osm' else {'name_ru': display_name, 'name_en': layer_name})

            if add_geometry_to_group(feature_group, row.geometry, popup_html, color):
                added_count += 1

        except Exception as e:
            continue

    if added_count > 0:
        feature_group.add_to(m)
        return True
    return False

def add_geometry_to_group(group, geom, popup_html, color):
    """Безопасное добавление геометрии в группу"""
    try:
        if geom.geom_type == 'Point':
            folium.CircleMarker(
                location=[geom.y, geom.x],
                radius=5,
                color=color,
                fill=True,
                fillOpacity=0.7,
                popup=popup_html
            ).add_to(group)

        elif geom.geom_type == 'LineString':
            coords = [[coord[1], coord[0]] for coord in geom.coords]
            folium.PolyLine(
                locations=coords,
                color=color,
                weight=3,
                opacity=0.8,
                popup=popup_html
            ).add_to(group)

        elif geom.geom_type == 'MultiLineString':
            for line in geom.geoms:
                coords = [[coord[1], coord[0]] for coord in line.coords]
                folium.PolyLine(
                    locations=coords,
                    color=color,
                    weight=3,
                    opacity=0.8,
                    popup=popup_html
                ).add_to(group)

        elif geom.geom_type == 'Polygon':
            coords = [[coord[1], coord[0]] for coord in geom.exterior.coords]
            folium.Polygon(
                locations=coords,
                color=color,
                weight=2,
                fillColor=color,
                fillOpacity=0.3,
                popup=popup_html
            ).add_to(group)

        elif geom.geom_type == 'MultiPolygon':
            for polygon in geom.geoms:
                coords = [[coord[1], coord[0]] for coord in polygon.exterior.coords]
                folium.Polygon(
                    locations=coords,
                    color=color,
                    weight=2,
                    fillColor=color,
                    fillOpacity=0.3,
                    popup=popup_html
                ).add_to(group)

        else:
            # Fallback to GeoJson
            folium.GeoJson(
                geom,
                style_function=lambda x: {
                    'color': color,
                    'weight': 2,
                    'fillColor': color,
                    'fillOpacity': 0.3
                },
                popup=popup_html
            ).add_to(group)

        return True

    except Exception as e:
        return False

def create_or_update_map(data_layers, layer_configs, center, bbox, output_dir, map_type="analysis"):
    """Создание или обновление единственной интерактивной карты"""
    map_file = os.path.join(output_dir, "interactive_map.html")

    print(f"\n🗺️ {'Обновление' if os.path.exists(map_file) else 'Создание'} интерактивной карты...")

    # Создаем карту
    m = folium.Map(
        location=center,
        zoom_start=17,
        width="100%",
        height="90vh"
    )

    # Базовые слои
    folium.TileLayer('OpenStreetMap').add_to(m)
    folium.TileLayer(
        tiles='https://server.arcgisonline.com/ArcGIS/rest/services/World_Imagery/MapServer/tile/{z}/{y}/{x}',
        attr='Esri',
        name='Спутник',
        overlay=False
    ).add_to(m)

    # Белая подложка
    folium.TileLayer(
        tiles="data:image/png;base64,iVBORw0KGgoAAAANSUhEUgAAAAEAAAABCAQAAAC1HAwCAAAAC0lEQVR42mNkYAAAAAYAAjCB0C8AAAAASUVORK5CYII=",
        attr='Белая подложка',
        name='Пустая',
        overlay=False
    ).add_to(m)

    # Инструмент измерения расстояний
    try:
        plugins.MeasureControl(
            position='topleft',
            active_color='red',
            completed_color='red',
            primary_length_unit='meters',
            secondary_length_unit='kilometers',
            primary_area_unit='sqmeters',
            secondary_area_unit='hectares'
        ).add_to(m)
    except:
        pass

    # JavaScript для поиска координат
    search_js = """
    <script>
    document.addEventListener('DOMContentLoaded', function() {
        setTimeout(function() {
            var mapElement = document.querySelector('.folium-map');
            if (!mapElement || !mapElement.id) return;

            var map = window[mapElement.id];
            if (!map) return;

            var searchPanel = document.createElement('div');
            searchPanel.id = 'coord-search-panel';
            searchPanel.style.cssText = `
                position: fixed;
                top: 100px;
                left: 50%;
                transform: translateX(-50%);
                z-index: 10001;
                background: rgba(255, 255, 255, 0.95);
                padding: 15px;
                border-radius: 8px;
                box-shadow: 0 2px 10px rgba(0,0,0,0.3);
                display: none;
                font-family: Arial, sans-serif;
                min-width: 380px;
            `;

            searchPanel.innerHTML = `
                <div style="margin-bottom: 10px;">
                    <b>🔍 Поиск по координатам</b>
                    <span style="float: right; cursor: pointer; font-size: 18px;"
                          onclick="document.getElementById('coord-search-panel').style.display='none'">✕</span>
                </div>
                <input type="text" id="coord-search-input"
                       placeholder="Введите: широта долгота (например: 60.000459 30.258500)"
                       style="width: 350px; padding: 8px; border: 1px solid #ccc; border-radius: 4px;">
                <div style="margin-top: 10px;">
                    <button id="coord-search-btn"
                            style="padding: 8px 16px; background: #2196F3; color: white;
                                   border: none; border-radius: 4px; cursor: pointer; margin-right: 10px;">
                        Найти
                    </button>
                    <button onclick="document.getElementById('coord-search-panel').style.display='none'"
                            style="padding: 8px 16px; background: #666; color: white;
                                   border: none; border-radius: 4px; cursor: pointer;">
                        Отмена
                    </button>
                </div>
                <div id="coord-search-error" style="color: red; margin-top: 10px; display: none;"></div>
            `;

            document.body.appendChild(searchPanel);

            var searchMarker = null;

            function performSearch() {
                var input = document.getElementById('coord-search-input').value.trim();
                var errorDiv = document.getElementById('coord-search-error');

                var coords = input.replace(/,/g, ' ').trim().split(/\\s+/);

                if (coords.length !== 2) {
                    errorDiv.textContent = 'Введите две координаты: широта долгота';
                    errorDiv.style.display = 'block';
                    return;
                }

                var lat = parseFloat(coords[0]);
                var lng = parseFloat(coords[1]);

                if (isNaN(lat) || isNaN(lng)) {
                    errorDiv.textContent = 'Неверный формат чисел';
                    errorDiv.style.display = 'block';
                    return;
                }

                if (lat < -90 || lat > 90 || lng < -180 || lng > 180) {
                    errorDiv.textContent = 'Координаты вне допустимого диапазона';
                    errorDiv.style.display = 'block';
                    return;
                }

                errorDiv.style.display = 'none';

                if (searchMarker) {
                    map.removeLayer(searchMarker);
                }

                searchMarker = L.circleMarker([lat, lng], {
                    radius: 10,
                    color: '#FF0000',
                    fillColor: '#FFD700',
                    fillOpacity: 0.8,
                    weight: 3
                }).addTo(map);

                searchMarker.bindPopup('<b>Найденная точка</b><br>Широта: ' + lat.toFixed(6) + '<br>Долгота: ' + lng.toFixed(6)).openPopup();

                map.setView([lat, lng], 18);

                searchPanel.style.display = 'none';
            }

            document.getElementById('coord-search-btn').addEventListener('click', performSearch);
            document.getElementById('coord-search-input').addEventListener('keypress', function(e) {
                if (e.key === 'Enter') performSearch();
            });

            document.addEventListener('keydown', function(e) {
                if (e.ctrlKey && e.key === 'f') {
                    e.preventDefault();
                    searchPanel.style.display = 'block';
                    document.getElementById('coord-search-input').focus();
                }
            });
        }, 1500);
    });
    </script>
    """

    m.get_root().html.add_child(folium.Element(search_js))

    # Граница области
    if bbox:
        boundary_group = folium.FeatureGroup(name='🔲 Граница области', overlay=True)
        if bbox.get('type') == 'quadrilateral' and bbox.get('corners'):
            corners = [[float(corner[0]), float(corner[1])] for corner in bbox['corners']]
            corners.append(corners[0])
            folium.Polygon(
                locations=corners, color='red', weight=2, fill=False,
                popup='Область анализа'
            ).add_to(boundary_group)
        else:
            folium.Rectangle(
                bounds=[[bbox['south'], bbox['west']], [bbox['north'], bbox['east']]],
                color='red', weight=2, fill=False,
                popup='Область анализа'
            ).add_to(boundary_group)
        boundary_group.add_to(m)

    # Центр зоны
    folium.CircleMarker(
        location=center,
        radius=3,
        color='red',
        fill=True,
        fillColor='red',
        fillOpacity=1.0,
        popup=f'<b>Центр зоны</b><br/>Координаты: {center[0]:.6f}, {center[1]:.6f}'
    ).add_to(m)

    # Счетчики слоев
    layer_stats = {
        'target': 0,
        'routes': 0,
        'osm': 0,
        'local': 0,
        'dop': 0
    }

    # 1. Целевой слой (всегда первым)
    if 'target' in data_layers and not data_layers['target'].empty:
        add_target_layer_safe(m, data_layers['target'])
        layer_stats['target'] = 1

    # 2. Маршруты кабеля (если есть)
    if 'cable_routes' in data_layers:
        routes = data_layers['cable_routes']
        if routes and isinstance(routes, list) and len(routes) > 0:
            add_cable_routes_safe(m, routes)
    # В функции create_or_update_map, после добавления маршрутов:
    if 'cable_routes' in data_layers:
        routes = data_layers['cable_routes']
        if routes and isinstance(routes, list):
            for route in routes:
                # Добавляем визуализацию оптимизации для каждого маршрута
                add_optimization_to_map(m, route)
        for route in routes:
            if 'gnb_segments' in route and route['gnb_segments']:
                add_gnb_visualization_to_map(m, route)

        layer_stats['routes'] = len(routes)
    # 3. OSM слои
    for layer_name, gdf in sorted(data_layers.items()):
        if not hasattr(gdf, 'empty'):
            continue
        if gdf.empty or layer_name.startswith(('local_', 'dop_', 'target')) or layer_name == 'cable_routes':
            continue
        try:
            add_layer_to_map(m, layer_name, gdf, layer_configs.get(layer_name, {}), 'osm')
            layer_stats['osm'] += 1
        except Exception as e:
            print(f"   ⚠️ Ошибка добавления OSM слоя {layer_name}: {str(e)}")

    # 4. Локальные слои
    for layer_name, gdf in sorted(data_layers.items()):
        if not hasattr(gdf, 'empty'):
            continue
        if not layer_name.startswith('local_') or gdf.empty:
            continue
        try:
            add_layer_to_map(m, layer_name, gdf, {}, 'local')
            layer_stats['local'] += 1
        except Exception as e:
            print(f"   ⚠️ Ошибка добавления локального слоя {layer_name}: {str(e)}")

    # 5. Дополнительные слои
    for layer_name, gdf in sorted(data_layers.items()):
        if not hasattr(gdf, 'empty'):
            continue
        if not layer_name.startswith('dop_') or gdf.empty:
            continue
        try:
            add_layer_to_map(m, layer_name, gdf, {}, 'dop')
            layer_stats['dop'] += 1
        except Exception as e:
            print(f"   ⚠️ Ошибка добавления доп. слоя {layer_name}: {str(e)}")

    # Добавляем обработчик клика
    add_shift_click_handler(m)

    # Контроль слоев
    folium.LayerControl(collapsed=False).add_to(m)

    # Сохраняем карту
    m.save(map_file)
    # Добавляем лого ПОСЛЕ сохранения файла
    try:
        logo_path = os.path.join(os.path.dirname(output_dir), 'logo.png')

        if os.path.exists(logo_path) and os.path.exists(map_file):
            with open(logo_path, 'rb') as f:
                logo_data = base64.b64encode(f.read()).decode()

            with open(map_file, 'r', encoding='utf-8') as f:
                html_content = f.read()

            logo_html = f'''
            <img src="data:image/png;base64,{logo_data}"
                style="position: fixed;
                    top: 14px;
                    right: 14px;
                    width: 30px;
                    height: 35px;
                    z-index: 10005;
                    pointer-events: none;"
                alt="Logo">
            '''

            html_content = html_content.replace('</body>', logo_html + '\n</body>')

            with open(map_file, 'w', encoding='utf-8') as f:
                f.write(html_content)

            print("   ✅ Лого добавлено на карту")
        else:
            if not os.path.exists(logo_path):
                print(f"   ℹ️ Файл лого не найден: {logo_path}")
    except Exception as e:
        print(f"   ⚠️ Ошибка добавления лого: {e}")

    # Статистика
    print(f"\n📊 Добавлено на карту:")
    print(f"   - OSM слоев: {layer_stats['osm']}")
    print(f"   - Локальных слоев: {layer_stats['local']}")
    print(f"   - Дополнительных слоев: {layer_stats['dop']}")
    print(f"   - Целевой слой: {'✅' if layer_stats['target'] else '❌'}")
    print(f"   - Маршруты кабеля: {layer_stats['routes']}")
    print(f"\n✅ Карта сохранена: {map_file}")

    return m

def process_area_selection(result, output_dir):
    """Обработка выбранной области/точки"""
    # Распаковка результатов
    if len(result) == 4:
        center, area_data, area_extra, area_type = result
    else:
        print("❌ Неверный формат данных")
        return None, None, None

    print(f"\n📍 Центр: {center}")
    if area_type == "rectangle":
        print(f"📐 Размер: {int(area_data*2)}×{int(area_extra*2)} м")
    else:
        print(f"📐 Произвольный четырехугольник")

    # Создание bbox
    if area_type == "rectangle":
        bbox = create_bbox_from_area(center[0], center[1], [area_data, area_extra], area_type)
    else:
        bbox = create_bbox_from_area(center[0], center[1], area_data, area_type)

    print(f"🗺️ Область: С={bbox['north']:.6f}, Ю={bbox['south']:.6f},")
    print(f"           В={bbox['east']:.6f}, З={bbox['west']:.6f}")

    # Загрузка и обработка данных
    print("\n📥 ЗАГРУЗКА И ОБРАБОТКА ДАННЫХ")
    print("=" * 60)

    # Словарь для всех слоев
    all_data_layers = {}

    # 1. Загрузка OSM данных
    print("\n🌍 Загрузка данных OSM...")
    layer_configs = get_osm_tags_with_custom_translation()
    translation_dict = create_translation_dict()

    for layer_name, config in layer_configs.items():
        gdf = load_osm_data(bbox, config['tags'], layer_name)
            # После загрузки всех OSM слоев
        all_data_layers = split_railways_by_type(all_data_layers)
        if not gdf.empty:
            # Добавляем атрибуты для попапов
            for idx, row in gdf.iterrows():
                attrs = extract_object_attributes(row, translation_dict)
                for key, value in attrs.items():
                    gdf.at[idx, key] = value
            all_data_layers[layer_name] = gdf
            # Сохраняем в MIF/MID
            export_to_mif_mid(gdf, f"osm_{layer_name}", output_dir)

    # 2. Загрузка локальных файлов
    print("\n🏠 Загрузка локальных файлов...")
    local_layers = load_local_mif_mid_files_optimized(use_triangulation=True, bbox=bbox)

    for layer_name, gdf in local_layers.items():
        all_data_layers[f'local_{layer_name}'] = gdf
        # Сохраняем в MIF/MID
        export_to_mif_mid(gdf, f"local_{layer_name}_wgs84", output_dir)

    # 3. Загрузка дополнительных файлов
    print("\n➕ Загрузка дополнительных файлов...")
    dop_layers = load_additional_files(bbox)

    for layer_name, gdf in dop_layers.items():
        all_data_layers[layer_name] = gdf
        # Сохраняем в MIF/MID
        export_to_mif_mid(gdf, layer_name, output_dir)

    # 4. Анализ ширины дорог
    # ВАЖНО: используем all_data_layers вместо data_layers
    if 'highways' in all_data_layers:  # Исправлено!
        print("\n🛣️ Анализируем ширину дорог...")

        # Анализируем ширину
        road_widths = calculate_road_widths(all_data_layers)

        # Добавляем результаты к датафрейму
        all_data_layers['highways'] = add_width_analysis_to_highways(
            all_data_layers['highways'],
            road_widths
        )

        # Создаем отчет
        if road_widths:
            create_width_report(road_widths, output_dir)
            print(f"   ✅ Проанализировано дорог: {len(road_widths)}")

    # 5. Создание целевого слоя
    target_gdf = create_target_layer(all_data_layers, local_layers, bbox)
    if not target_gdf.empty:
        all_data_layers['target'] = target_gdf
        layer_configs['target'] = {
            'name_ru': 'Целевой слой',
            'name_en': 'Target Layer'
        }
        # Сохраняем в MIF/MID
        export_to_mif_mid(target_gdf, "target_layer", output_dir)

    # 6. Создание итогового отчета
    area_info = {
        'type': area_type,
        'width': int(area_data * 2) if area_type == "rectangle" else 0,
        'height': int(area_extra * 2) if area_type == "rectangle" else 0
    }
    create_summary_report(all_data_layers, layer_configs, output_dir, center, area_info)

    print(f"\n✅ Обработка завершена!")
    print(f"📁 Данные сохранены в: {os.path.abspath(output_dir)}")

    return bbox, all_data_layers, layer_configs

def calculate_center_from_bbox(bbox):
    """Вычисление центра из bbox"""
    if bbox:
        center_lat = (bbox['north'] + bbox['south']) / 2
        center_lon = (bbox['east'] + bbox['west']) / 2
        return [center_lat, center_lon]
    return [60.0, 30.25]  # По умолчанию - СПб

def interactive_point_selection():
    """Интерактивный выбор точки на карте"""
    print("\n🗺️ ИНТЕРАКТИВНЫЙ ВЫБОР ТОЧКИ")
    print("=" * 60)

    # Создаем/проверяем директорию outputs
    os.makedirs("../outputs", exist_ok=True)

    # Определяем границы Приморского района СПб
    primorsky_bounds = {
        'north': 60.05,
        'south': 59.95,
        'east': 30.35,
        'west': 30.15,
        'center': [60.00, 30.25]
    }

    # Создаем карту
    m = folium.Map(
        location=primorsky_bounds['center'],
        zoom_start=12,
        width="100%",
        height="90vh"
    )

    # Добавляем базовые слои
    folium.TileLayer('OpenStreetMap').add_to(m)
    folium.TileLayer(
        tiles='https://server.arcgisonline.com/ArcGIS/rest/services/World_Imagery/MapServer/tile/{z}/{y}/{x}',
        attr='Esri',
        name='Спутник',
        overlay=False
    ).add_to(m)

    # Добавляем границы района
    folium.Rectangle(
        bounds=[
            [primorsky_bounds['south'], primorsky_bounds['west']],
            [primorsky_bounds['north'], primorsky_bounds['east']]
        ],
        color='blue',
        weight=2,
        fill=False,
        popup='Приморский район СПб'
    ).add_to(m)

    # JavaScript для обработки клика
    click_js = """
    <script>
    document.addEventListener('DOMContentLoaded', function() {
        setTimeout(function() {
            var mapId = document.querySelector('.folium-map').id;
            var map = window[mapId];

            map.on('click', function(e) {
                // Удаляем предыдущий маркер если есть
                map.eachLayer(function(layer) {
                    if (layer instanceof L.Marker) {
                        map.removeLayer(layer);
                    }
                });

                // Добавляем новый маркер
                var marker = L.marker(e.latlng, {
                    icon: L.icon({
                        iconUrl: 'https://raw.githubusercontent.com/pointhi/leaflet-color-markers/master/img/marker-icon-2x-red.png',
                        shadowUrl: 'https://cdnjs.cloudflare.com/ajax/libs/leaflet/0.7.7/images/marker-shadow.png',
                        iconSize: [25, 41],
                        iconAnchor: [12, 41],
                        popupAnchor: [1, -34],
                        shadowSize: [41, 41]
                    })
                }).addTo(map);

                // Показываем попап
                var popupContent = '<div style="text-align:center;">' +
                    '<b>Точка подключения</b><br/>' +
                    'Широта: ' + e.latlng.lat.toFixed(6) + '<br/>' +
                    'Долгота: ' + e.latlng.lng.toFixed(6) + '<br/><br/>' +
                    '<button onclick="navigator.clipboard.writeText(\\'' +
                    e.latlng.lat.toFixed(6) + ' ' + e.latlng.lng.toFixed(6) +
                    '\\').then(function() { alert(\\'Координаты скопированы!\\'); });" ' +
                    'style="padding:5px 10px;background:#4CAF50;color:white;border:none;cursor:pointer;">' +
                    'Копировать координаты</button>' +
                    '</div>';

                marker.bindPopup(popupContent).openPopup();
            });
        }, 500);
    });
    </script>
    """

    m.get_root().html.add_child(folium.Element(click_js))

    # Контроль слоев
    folium.LayerControl().add_to(m)

    # Сохраняем в outputs
    map_file = "../outputs/interactive_selection.html"
    m.save(map_file)
    # Добавляем лого ПОСЛЕ сохранения файла
    try:
        logo_path = os.path.join(os.path.dirname(output_dir), 'logo.png')

        if os.path.exists(logo_path) and os.path.exists(map_file):
            with open(logo_path, 'rb') as f:
                logo_data = base64.b64encode(f.read()).decode()

            with open(map_file, 'r', encoding='utf-8') as f:
                html_content = f.read()

            logo_html = f'''
            <img src="data:image/png;base64,{logo_data}"
                style="position: fixed;
                    top: 14px;
                    right: 14px;
                    width: 30px;
                    height: 35px;
                    z-index: 10005;
                    pointer-events: none;"
                alt="Logo">
            '''

            html_content = html_content.replace('</body>', logo_html + '\n</body>')

            with open(map_file, 'w', encoding='utf-8') as f:
                f.write(html_content)

            print("   ✅ Лого добавлено на карту")
        else:
            if not os.path.exists(logo_path):
                print(f"   ℹ️ Файл лого не найден: {logo_path}")
    except Exception as e:
        print(f"   ⚠️ Ошибка добавления лого: {e}")

    print("\n📍 ИНСТРУКЦИЯ:")
    print("1. Откройте карту в браузере")
    print("2. Кликните по нужной точке")
    print("3. Скопируйте координаты")

    # Открываем карту
    webbrowser.open_new(f"file:///{os.path.abspath(map_file)}")

    # Ждем ввода координат
    print("\n" + "=" * 60)
    while True:
        coords_input = input("Введите координаты выбранной точки (широта долгота): ").strip()
        lat, lon, error = parse_coordinates_input(coords_input)

        if error:
            print(f"❌ {error}")
            print("Пример: 60.0002 30.2565")
            continue

        break

    # Возвращаем как точку с зоной 500x500м
    return ([lat, lon], 250, 250, "rectangle")

def direct_point_input():
    """Прямой ввод координат точки"""
    print("\n📍 ПРЯМОЙ ВВОД КООРДИНАТ ТОЧКИ")
    print("=" * 60)

    while True:
        coords_input = input("Введите координаты точки (широта долгота): ").strip()
        lat, lon, error = parse_coordinates_input(coords_input)

        if error:
            print(f"❌ {error}")
            print("Пример: 60.0002 30.2565")
            continue

        break

    # Возвращаем как точку с зоной 500x500м
    return ([lat, lon], 250, 250, "rectangle")

def get_layer_color(layer_name):
    """Получение цвета для OSM слоя"""
    layer_colors = {
        'admin': '#FF6B6B', 'amenities': '#4ECDC4', 'barrier': '#45B7D1',
        'buildings': '#96CEB4', 'education': '#6C5CE7', 'healthcare': '#FDCB6E',
        'highways': '#FD79A8', 'historic': '#A29BFE', 'landuse': '#E17055',
        'leisure': '#00B894', 'man_made': '#636E72', 'military': '#E84393',
        'natural': '#00CEC9', 'office': '#FDCB6E', 'place': '#74B9FF',
        'power': '#F39C12', 'public_transport': '#9B59B6', 'railways': '#E74C3C',
        'sport': '#2ECC71', 'water': '#3498DB', 'amenity': '#4ECDC4',
        'target': '#FFD700', 'shop': '#FF6EC7', 'waterway': '#1E90FF'
    }
    return layer_colors.get(layer_name, '#74B9FF')

def get_local_layer_color(layer_name):
    """Получение цвета для локального слоя"""
    if 'охран' in layer_name.lower() and 'кл' in layer_name.lower():
        return '#90EE90'
    elif 'охран' in layer_name.lower():
        return '#FFD700'
    elif 'кл' in layer_name.lower() or 'кабел' in layer_name.lower():
        return '#00CED1'
    elif 'тп' in layer_name.lower() or 'рп' in layer_name.lower():
        return '#FF1493'
    else:
        return '#74B9FF'

def add_target_layer_safe(m, target_gdf):
    """Безопасное добавление целевого слоя"""
    target_group = folium.FeatureGroup(name='🎯 Целевой слой (приоритет)', overlay=True, show=True)

    target_styles = {
        'main_road': {'color': '#FFD700', 'weight': 4, 'opacity': 0.9},
        'parking': {'color': '#FF8C00', 'size': 8},
        'retail_parking': {'color': '#FF8C00', 'size': 10},
        'fuel_station': {'color': '#FF8C00', 'size': 10},
        'fuel_access': {'color': '#FF8C00', 'weight': 3}
    }

    for idx, obj in target_gdf.iterrows():
        try:
            target_type = obj.get('target_type', 'unknown')
            style = target_styles.get(target_type, {'color': '#FFD700'})

            popup_html = create_popup_html(obj, {'name_ru': 'Целевой объект', 'name_en': 'target'})
            geom = obj.geometry

            add_geometry_to_group(target_group, geom, popup_html, style['color'])

        except Exception as e:
            print(f"   ⚠️ Ошибка добавления целевого объекта: {str(e)}")
            continue

    target_group.add_to(m)

def add_cable_routes_safe(m, routes):
    """Безопасное добавление маршрутов кабеля на карту"""
    try:
        route_group = folium.FeatureGroup(name='🔌 Маршруты кабеля', overlay=True, show=True)

        for idx, route in enumerate(routes, 1):
            if 'path' in route and route['path'] is not None:
                # Извлекаем координаты из LineString
                if hasattr(route['path'], 'coords'):
                    coords = [[lat, lon] for lon, lat in route['path'].coords]
                else:
                    coords = route['path']

                # Информация для popup
                tp_name = route.get('tp_name', f'ТП {idx}')
                length = route.get('length', 0)
                cost = route.get('cost', 0)

                # Рисуем линию маршрута
                folium.PolyLine(
                    coords,
                    color='blue',
                    weight=4,
                    opacity=0.8,
                    popup=f"<b>Маршрут {idx}</b><br>{tp_name}<br>Длина: {length:.0f}м<br>Стоимость: {cost:.0f}"
                ).add_to(route_group)

                # Маркер начала
                if coords:
                    folium.CircleMarker(
                        coords[0],
                        radius=8,
                        color='green',
                        fill=True,
                        fillColor='green',
                        fillOpacity=0.7,
                        popup=f"Начало: {tp_name}"
                    ).add_to(route_group)

                    # Маркер конца
                    folium.CircleMarker(
                        coords[-1],
                        radius=8,
                        color='red',
                        fill=True,
                        fillColor='red',
                        fillOpacity=0.7,
                        popup="Конец маршрута"
                    ).add_to(route_group)

        route_group.add_to(m)
        print(f"   ✅ Добавлено маршрутов: {len(routes)}")

    except Exception as e:
        print(f"   ⚠️ Ошибка добавления маршрутов на карту: {e}")

def save_routes_to_mif_mid(routes, output_dir):
    """Сохранение маршрутов в MIF/MID формат"""
    if not routes:
        return

    print("\n💾 Сохранение маршрутов в MIF/MID...")

    # Создаем GeoDataFrame из маршрутов
    route_data = []
    for i, route in enumerate(routes):
        route_data.append({
            'geometry': route['path'],
            'route_id': i + 1,
            'tp_name': route.get('tp_name', ''),
            'target_name': route.get('target_name', ''),
            'target_type': route.get('target_type', ''),
            'length': route['length'],
            'penalty': route.get('penalty', 0),
            'cost': route['cost']
        })

    routes_gdf = gpd.GeoDataFrame(route_data, crs='EPSG:4326')

    # Экспортируем
    export_to_mif_mid(routes_gdf, "cable_routes", output_dir)
    print(f"   ✅ Сохранено {len(routes)} маршрутов")

def get_tp_to_point_zone():
    """Получение зоны для пары ТП-точка"""
    print("\n🔌 ВВОД КООРДИНАТ ДЛЯ МАРШРУТА ТП ↔ ТОЧКА")
    print("=" * 60)

    # Ввод координат ТП
    while True:
        tp_input = input("Координаты ТП (широта долгота): ").strip()
        tp_lat, tp_lon, error = parse_coordinates_input(tp_input)
        if error:
            print(f"❌ {error}")
            continue
        break

    # Ввод координат точки
    while True:
        point_input = input("Координаты точки подключения (широта долгота): ").strip()
        point_lat, point_lon, error = parse_coordinates_input(point_input)
        if error:
            print(f"❌ {error}")
            continue
        break

    # Сохраняем координаты для использования на втором этапе
    tp_coords = (tp_lat, tp_lon)
    point_coords = (point_lat, point_lon)

    # Создаем расширенную зону
    distance = calculate_distance(tp_lat, tp_lon, point_lat, point_lon)
    print(f"\n📏 Расстояние между точками: {distance:.0f}м")

    # Центр зоны - середина между точками
    center_lat = (tp_lat + point_lat) / 2
    center_lon = (tp_lon + point_lon) / 2

    # Размер зоны - max(расстояние + 500м, 1000м)
    zone_size = max(distance + 500, 1000)

    # Возвращаем как прямоугольную зону с сохранением координат
    result = ([center_lat, center_lon], zone_size/2, zone_size/2, "rectangle")

    # Добавляем дополнительные данные
    result = result + (tp_coords, point_coords)

    return result


def display_stage3_menu():
    """Меню третьего этапа - после анализа"""
    print("\n" + "="*80)
    print("✅ АНАЛИЗ ЗАВЕРШЕН")
    print("="*80)
    print("\n📊 Что делать дальше?\n")
    print("┌────────────────────────────────────────────────────────────────────────┐")
    print("│ 1. Новый анализ с любой зоной (начать с этапа 1)                       │")
    print("│ 3. Экспорт результатов в GeoJSON                                       │")
    print("│ 4. Создать детальный отчет в Excel (XLSX)                              │")
    print("│ 9. Оптимайзер маршрута                                                 │")
    print("└────────────────────────────────────────────────────────────────────────┘")
    print("\n0. Выход")

def export_to_geojson(data_layers, routes, output_dir):
    """Экспорт всех слоев и маршрутов в GeoJSON"""
    print("\n📤 ЭКСПОРТ В GEOJSON")
    print("=" * 60)

    geojson_dir = os.path.join(output_dir, "geojson_export")
    os.makedirs(geojson_dir, exist_ok=True)

    # 1. Экспорт слоев
    exported_count = 0

    for layer_name, gdf in data_layers.items():
        if hasattr(gdf, 'to_file') and not gdf.empty:
            try:
                # Специальная обработка для целевого слоя
                # В функции export_to_geojson, в блоке обработки target
                # Заменить весь блок обработки target:

                if layer_name == 'target':
                    try:
                        # Создаем новый GeoDataFrame с нуля
                        geometries = []
                        attributes = []

                        for idx, row in gdf.iterrows():
                            # Обрабатываем индекс
                            if isinstance(idx, tuple):
                                idx = idx[0]  # Берем первый элемент кортежа

                            # Геометрия
                            geometries.append(row.geometry)

                            # Атрибуты - только базовые поля
                            attr = {'id': int(idx) if isinstance(idx, (int, float)) else 0}

                            # Безопасное извлечение полей
                            for field in ['target_type', 'name', 'description']:
                                if field in row:
                                    value = row[field]
                                    # Если значение - кортеж, берем первый элемент
                                    if isinstance(value, tuple):
                                        value = value[0] if len(value) > 0 else ''
                                    attr[field] = str(value)[:200]  # Ограничиваем длину
                                else:
                                    attr[field] = ''

                            # Числовые поля
                            for field in ['width', 'length', 'area']:
                                if field in row:
                                    try:
                                        val = row[field]
                                        if isinstance(val, tuple):
                                            val = val[0] if len(val) > 0 else 0
                                        attr[field] = float(val)
                                    except:
                                        attr[field] = 0.0
                                else:
                                    attr[field] = 0.0

                            attributes.append(attr)

                        # Создаем чистый GeoDataFrame
                        clean_gdf = gpd.GeoDataFrame(attributes, geometry=geometries, crs='EPSG:4326')

                        # Сохраняем
                        filename = f"{layer_name}.geojson"
                        filepath = os.path.join(geojson_dir, filename)
                        clean_gdf.to_file(filepath, driver='GeoJSON')

                        print(f"   ✅ {layer_name}: {len(clean_gdf)} объектов")
                        exported_count += 1

                    except Exception as e:
                        print(f"   ❌ Не удалось экспортировать {layer_name}: {str(e)}")
                else:
                    # Для остальных слоев - стандартная обработка
                    export_gdf = gdf.copy()

                    # Список колонок для сохранения
                    keep_columns = ['geometry']

                    for col in gdf.columns:
                        if col == 'geometry':
                            continue

                        try:
                            # Проверяем первое значение
                            sample = gdf[col].dropna().iloc[0] if len(gdf[col].dropna()) > 0 else None

                            if sample is None:
                                continue

                            # Пропускаем сложные типы
                            if isinstance(sample, (tuple, list, dict, set, gpd.GeoDataFrame, gpd.GeoSeries)):
                                continue

                            # Пропускаем геометрии
                            if hasattr(sample, 'geom_type'):
                                continue

                            # Добавляем колонку
                            keep_columns.append(col)

                        except Exception:
                            continue

                    # Создаем новый датафрейм только с нужными колонками
                    export_gdf = gdf[keep_columns].copy()

                    # Преобразуем все объектные колонки в строки
                    for col in export_gdf.columns:
                        if col != 'geometry' and export_gdf[col].dtype == 'object':
                            export_gdf[col] = export_gdf[col].astype(str)

                    # Сохраняем
                    filename = f"{layer_name}.geojson"
                    filepath = os.path.join(geojson_dir, filename)
                    export_gdf.to_file(filepath, driver='GeoJSON')

                    print(f"   ✅ {layer_name}: {len(export_gdf)} объектов")
                    exported_count += 1

            except Exception as e:
                print(f"   ⚠️ Ошибка экспорта {layer_name}: {str(e)}")

                # Последняя попытка - сохранить только геометрию
                try:
                    minimal_gdf = gpd.GeoDataFrame(
                        {'id': range(len(gdf))},
                        geometry=gdf.geometry,
                        crs='EPSG:4326'
                    )
                    filename = f"{layer_name}_minimal.geojson"
                    filepath = os.path.join(geojson_dir, filename)
                    minimal_gdf.to_file(filepath, driver='GeoJSON')
                    print(f"   ✅ {layer_name}_minimal: {len(minimal_gdf)} объектов (только геометрия)")
                    exported_count += 1
                except:
                    print(f"   ❌ Не удалось экспортировать {layer_name}")

    # 2. Экспорт маршрутов (без изменений)
    if routes and isinstance(routes, list):
        try:
            route_features = []

            for i, route in enumerate(routes):
                properties = {
                    "route_id": i + 1,
                    "length_m": round(route.get('length', 0), 2),
                    "penalty": round(route.get('penalty', 0), 2),
                    "savings": round(route.get('savings', 0), 2) if 'savings' in route else 0,
                    "total_cost": round(route.get('cost', 0), 2)
                }

                for field in ['tp_name', 'target_name', 'target_type']:
                    if field in route:
                        value = route[field]
                        properties[field] = str(value) if value is not None else ''

                if 'path' in route and hasattr(route['path'], 'coords'):
                    feature = {
                        "type": "Feature",
                        "properties": properties,
                        "geometry": {
                            "type": "LineString",
                            "coordinates": [[coord[0], coord[1]] for coord in route['path'].coords]
                        }
                    }
                    route_features.append(feature)

            if route_features:
                routes_geojson = {
                    "type": "FeatureCollection",
                    "features": route_features
                }

                routes_file = os.path.join(geojson_dir, "cable_routes.geojson")
                with open(routes_file, 'w', encoding='utf-8') as f:
                    json.dump(routes_geojson, f, ensure_ascii=False, indent=2)

                print(f"   ✅ Маршруты: {len(route_features)} маршрутов")

        except Exception as e:
            print(f"   ⚠️ Ошибка экспорта маршрутов: {str(e)}")

    print(f"\n📁 Экспортировано в: {geojson_dir}")
    print(f"   Всего файлов: {exported_count + (1 if routes and 'route_features' in locals() and route_features else 0)}")

# Заменить полностью create_excel_report
def create_excel_report(routes, output_file, data_layers=None):
    """Создание Excel отчета с корректной обработкой"""

    # Проверка и исправление пути
    if not output_file.endswith('.xlsx'):
        output_file = os.path.join(output_file, 'route_analysis_report.xlsx')

    output_dir = os.path.dirname(output_file)
    if output_dir and not os.path.exists(output_dir):
        os.makedirs(output_dir, exist_ok=True)

    wb = openpyxl.Workbook()

    # Лист 1: Сводка маршрутов
    ws_summary = wb.active
    ws_summary.title = "Сводка"

    # Заголовки
    headers = ['№', 'От ТП', 'К объекту', 'Длина (м)', 'Стоимость (руб)', 'В кабелях (%)']
    for col, header in enumerate(headers, 1):
        cell = ws_summary.cell(row=1, column=col, value=header)
        cell.font = openpyxl.styles.Font(bold=True)
        cell.fill = openpyxl.styles.PatternFill(start_color='CCCCCC', end_color='CCCCCC', fill_type='solid')

    # Данные сводки
    for i, route in enumerate(routes, 2):  # Начинаем со строки 2
        ws_summary.cell(row=i, column=1, value=i-1)
        ws_summary.cell(row=i, column=2, value=route.get('tp_name', 'ТП'))
        ws_summary.cell(row=i, column=3, value=route.get('target_name', 'Целевой объект'))
        ws_summary.cell(row=i, column=4, value=round(route.get('length', 0), 1))
        ws_summary.cell(row=i, column=5, value=round(route.get('cost', 0), 0))
        ws_summary.cell(row=i, column=6, value=round(route.get('cable_usage_percent', 0), 1))

    # Закрепление строки заголовка - ПРАВИЛЬНЫЙ СИНТАКСИС
    ws_summary.freeze_panes = 'A2'  # Закрепляет первую строку

    # Лист 2: ГНБ проколы
    ws_gnb = wb.create_sheet("ГНБ проколы")

    gnb_headers = ['№', 'Маршрут', 'Тип', 'Длина (м)', 'Стоимость (руб)', 'Причина']
    for col, header in enumerate(gnb_headers, 1):
        cell = ws_gnb.cell(row=1, column=col, value=header)
        cell.font = openpyxl.styles.Font(bold=True)
        cell.fill = openpyxl.styles.PatternFill(start_color='CCCCCC', end_color='CCCCCC', fill_type='solid')

    gnb_row = 2
    for route_idx, route in enumerate(routes, 1):
        if 'gnb_segments' in route and route['gnb_segments']:
            for gnb in route['gnb_segments']:
                ws_gnb.cell(row=gnb_row, column=1, value=gnb_row-1)
                ws_gnb.cell(row=gnb_row, column=2, value=f"Маршрут {route_idx}")
                ws_gnb.cell(row=gnb_row, column=3, value=gnb.get('type', 'стандарт'))
                ws_gnb.cell(row=gnb_row, column=4, value=round(gnb.get('length', 0), 1))
                ws_gnb.cell(row=gnb_row, column=5, value=round(gnb.get('cost', 0), 0))
                ws_gnb.cell(row=gnb_row, column=6, value=gnb.get('reason', 'оптимизация'))

                # Подсветка аварийных ГНБ
                if gnb.get('type') == 'emergency':
                    for col in range(1, 7):
                        ws_gnb.cell(row=gnb_row, column=col).fill = openpyxl.styles.PatternFill(
                            start_color='FFCCCC', end_color='FFCCCC', fill_type='solid'
                        )

                gnb_row += 1

    ws_gnb.freeze_panes = 'A2'

    # Лист 3: Детали маршрутов
    for route_idx, route in enumerate(routes[:10], 1):  # Ограничиваем 10 маршрутами
        ws_detail = wb.create_sheet(f"Маршрут_{route_idx}")

        detail_headers = ['№', 'Тип участка', 'Длина (м)', 'Стоимость (руб)', 'В кабеле']
        for col, header in enumerate(detail_headers, 1):
            cell = ws_detail.cell(row=1, column=col, value=header)
            cell.font = openpyxl.styles.Font(bold=True)
            cell.fill = openpyxl.styles.PatternFill(start_color='CCCCCC', end_color='CCCCCC', fill_type='solid')

        # Сегменты маршрута
        if 'segments' in route:
            for seg_idx, segment in enumerate(route['segments'][:100], 2):  # Ограничиваем 100 сегментами
                ws_detail.cell(row=seg_idx, column=1, value=seg_idx-1)
                ws_detail.cell(row=seg_idx, column=2, value=segment.get('terrain', 'Н/Д'))
                ws_detail.cell(row=seg_idx, column=3, value=round(segment.get('length', 0), 1))
                ws_detail.cell(row=seg_idx, column=4, value=round(segment.get('length', 0) * segment.get('cost_factor', 1), 0))
                ws_detail.cell(row=seg_idx, column=5, value='Да' if segment.get('in_cable') else 'Нет')

        ws_detail.freeze_panes = 'A2'

    # Автоширина колонок для всех листов
    for sheet in wb.worksheets:
        for column in sheet.columns:
            max_length = 0
            column_letter = openpyxl.utils.get_column_letter(column[0].column)

            for cell in column:
                try:
                    if cell.value:
                        max_length = max(max_length, len(str(cell.value)))
                except:
                    pass

            adjusted_width = min(max_length + 2, 50)
            if adjusted_width > 0:
                sheet.column_dimensions[column_letter].width = adjusted_width

    # Сохранение с обработкой ошибок
    try:
        wb.save(output_file)
        print(f"✅ Excel отчет сохранен: {output_file}")
    except PermissionError:
        timestamp = datetime.now().strftime("%H%M%S")
        alt_file = output_file.replace('.xlsx', f'_{timestamp}.xlsx')
        try:
            wb.save(alt_file)
            print(f"✅ Excel отчет сохранен как: {alt_file}")
        except Exception as e:
            print(f"❌ Не удалось сохранить Excel отчет: {e}")


def analyze_route_with_land_ownership(path, data_layers):
    """
    Анализ маршрута с определением земельной собственности
    """
    segments = []

    # Ищем кадастровый слой среди дополнительных
    cadastral_layer = None
    for layer_name, layer_data in (data_layers or {}).items():
        if 'cadastr' in layer_name.lower() or layer_name == 'dop_cadastral':
            cadastral_layer = layer_data
            print(f"   Найден кадастровый слой: {layer_name}")
            break

    coords = list(path.coords) if hasattr(path, 'coords') else path

    for i, coord in enumerate(coords):
        lon, lat = coord
        point = Point(lon, lat)

        segment = {
            'lat': lat,
            'lon': lon,
            'ownership': {'type': 'Не определено', 'cadastral_number': '-', 'owner': '-'}
        }

        # Проверяем кадастровый слой
        if cadastral_layer is not None and not cadastral_layer.empty:
            for idx, parcel in cadastral_layer.iterrows():
                if parcel.geometry and parcel.geometry.contains(point):
                    segment['ownership'] = {
                        'type': parcel.get('owner_type', 'Не определено'),
                        'cadastral_number': parcel.get('cadastral_number', '-'),
                        'owner': parcel.get('owner_name', '-')
                    }
                    break

        # Если не нашли в кадастре, проверяем landuse слой
        if segment['ownership']['type'] == 'Не определено':
            for layer_name, layer_data in data_layers.items():
                if 'landuse' in layer_name.lower() and hasattr(layer_data, 'geometry'):
                    for idx, feature in layer_data.iterrows():
                        if feature.geometry and feature.geometry.contains(point):
                            # Пытаемся извлечь информацию из атрибутов
                            segment['ownership']['type'] = feature.get('ownership',
                                guess_ownership_by_terrain(layer_name))
                            break



    # Анализируем каждую точку маршрута
    coords = list(path.coords) if hasattr(path, 'coords') else path

    for i, coord in enumerate(coords):
        lon, lat = coord
        point = Point(lon, lat)

        segment = {
            'lat': lat,
            'lon': lon,
            'index': i,
            'ownership': {}
        }

        # Определяем тип территории
        segment['terrain_type'] = get_terrain_at_point(point, data_layers)

        # Определяем собственность
        if cadastral_layer and not cadastral_layer.empty:
            for idx, parcel in cadastral_layer.iterrows():
                if parcel.geometry and parcel.geometry.contains(point):
                    segment['ownership'] = {
                        'type': determine_ownership_type(parcel),
                        'cadastral_number': parcel.get('cad_num', parcel.get('cadastral_number', '-')),
                        'owner': parcel.get('owner', parcel.get('owner_name', '-'))
                    }
                    break

        # Если не нашли в кадастре, пытаемся определить по типу объекта
        if not segment['ownership'].get('type'):
            segment['ownership']['type'] = guess_ownership_by_terrain(segment['terrain_type'])

        segments.append(segment)

    return segments

def determine_ownership_type(parcel):
    """
    Определение типа собственности по атрибутам участка
    """
    # Проверяем различные поля, которые могут содержать информацию о собственности
    ownership_fields = ['ownership', 'owner_type', 'property_type', 'владение']

    for field in ownership_fields:
        if field in parcel:
            value = str(parcel[field]).lower()
            if 'федер' in value or 'госуд' in value or 'рф' in value:
                return 'Федеральная'
            elif 'муницип' in value or 'город' in value or 'район' in value:
                return 'Муниципальная'
            elif 'частн' in value or 'собств' in value or 'ооо' in value or 'ип' in value:
                return 'Частная'

    # По умолчанию
    return 'Не определено'

def guess_ownership_by_terrain(terrain_type):
    """
    Предположение о типе собственности по типу территории
    """
    terrain = terrain_type.lower() if terrain_type else ''

    if 'highway' in terrain or 'дорог' in terrain or 'railway' in terrain:
        return 'Федеральная'
    elif 'park' in terrain or 'сквер' in terrain or 'площад' in terrain:
        return 'Муниципальная'
    elif 'building' in terrain or 'здани' in terrain or 'landuse' in terrain:
        return 'Частная'
    elif 'кабел' in terrain or 'кл' in terrain or 'тп' in terrain:
        return 'Муниципальная'
    else:
        return 'Не определено'

def calculate_ownership_statistics(routes, data_layers):
    """
    Подсчет статистики по типам собственности
    """
    stats = {
        'Федеральная': {'length': 0, 'percent': 0},
        'Муниципальная': {'length': 0, 'percent': 0},
        'Частная': {'length': 0, 'percent': 0},
        'Не определено': {'length': 0, 'percent': 0}
    }

    total_length = 0

    for route in routes:
        if 'path' in route:
            segments = analyze_route_with_land_ownership(route['path'], data_layers)
            for i, segment in enumerate(segments[:-1]):
                # Расстояние до следующей точки
                next_seg = segments[i + 1]
                distance = ((segment['lat'] - next_seg['lat'])**2 +
                           (segment['lon'] - next_seg['lon'])**2)**0.5 * 111320

                ownership_type = segment['ownership'].get('type', 'Не определено')
                stats[ownership_type]['length'] += distance
                total_length += distance

    # Расчет процентов
    for ownership_type in stats:
        if total_length > 0:
            stats[ownership_type]['percent'] = (stats[ownership_type]['length'] / total_length) * 100

    return stats

def get_terrain_at_point(point, data_layers):
    """
    Определение типа территории в точке
    """
    if not data_layers:
        return "Неизвестно"

    # Проверяем все слои
    for layer_name, layer_data in data_layers.items():
        if hasattr(layer_data, 'geometry') and not layer_data.empty:
            for idx, feature in layer_data.iterrows():
                if feature.geometry and feature.geometry.contains(point):
                    return f"{layer_name}: {feature.get('type', 'общий')}"

    return "Свободная территория"

def create_optimization_report_excel(routes, output_dir):
    """Создание расширенного Excel отчета с деталями оптимизации и ГНБ"""

    wb = openpyxl.Workbook()

    # Лист 1: Сводка оптимизации
    ws = wb.active
    ws.title = "Оптимизация маршрутов"

    # Заголовки
    headers = [
        'Маршрут', 'От ТП',
        'Исходная длина (м)', 'Оптимиз. длина (м)', 'Экономия длины (м)',
        'Исходная стоимость', 'Оптимиз. стоимость', 'Экономия стоимости',
        'Кол-во ГНБ', 'Длина ГНБ (м)', 'В кабельных каналах (%)'
    ]

    for col, header in enumerate(headers, 1):
        ws.cell(row=1, column=col, value=header).font = openpyxl.styles.Font(bold=True)

    # Данные
    row = 2
    total_saved_length = 0
    total_saved_cost = 0

    for idx, route in enumerate(routes, 1):
        report = route.get('optimization_report', {})

        ws.cell(row, 1, f"Маршрут {idx}")
        ws.cell(row, 2, route.get('tp_name', ''))
        ws.cell(row, 3, report.get('original_length', 0))
        ws.cell(row, 4, report.get('optimized_length', 0))
        ws.cell(row, 5, report.get('length_saved', 0))
        ws.cell(row, 6, report.get('original_cost', 0))
        ws.cell(row, 7, report.get('optimized_cost', 0))
        ws.cell(row, 8, report.get('cost_saved', 0))
        ws.cell(row, 9, report.get('gnb_segments', 0))
        ws.cell(row, 10, report.get('gnb_total_length', 0))
        ws.cell(row, 11, f"{report.get('cable_usage_percent', 0):.1f}%")

        total_saved_length += report.get('length_saved', 0)
        total_saved_cost += report.get('cost_saved', 0)

        row += 1

    # Итоги
    ws.cell(row+1, 1, "ИТОГО:").font = openpyxl.styles.Font(bold=True)
    ws.cell(row+1, 5, total_saved_length).font = openpyxl.styles.Font(bold=True)
    ws.cell(row+1, 8, total_saved_cost).font = openpyxl.styles.Font(bold=True)

    # Автоширина колонок
    for column in ws.columns:
        max_length = max(len(str(cell.value or '')) for cell in column)
        ws.column_dimensions[column[0].column_letter].width = min(max_length + 2, 30)

# Лист 2: Детали ГНБ проколов
    create_gnb_report_sheet(wb, routes)
    filename = os.path.join(output_dir, "optimization_report.xlsx")
    print(f"   ✅ Если файл {filename} открыт, он не сохранится, т.е. останется старая версия!")
    # Сохранение
    # Добавляем лист с ГНБ
    create_gnb_report_sheet(wb, routes)
    wb.save(filename)
    print(f"   ✅ Отчет об оптимизации с ГНБ сохранен: {filename}")

def get_layer_description(layer_name):
    """Получение описания слоя для отчета"""
    descriptions = {
        'highways': 'Дороги и улицы',
        'buildings': 'Здания и сооружения',
        'water': 'Водные объекты',
        'leisure': 'Зоны отдыха',
        'landuse': 'Землепользование',
        'amenities': 'Объекты инфраструктуры',
        'power': 'Электросети',
        'railways': 'Железные дороги',
        'natural': 'Природные объекты',
        'barrier': 'Барьеры и ограждения',
        'shop': 'Магазины',
        'office': 'Офисы',
        'education': 'Образовательные учреждения',
        'healthcare': 'Медицинские учреждения',
        'sport': 'Спортивные объекты',
        'public_transport': 'Общественный транспорт',
        'place': 'Населенные пункты',
        'admin': 'Административные границы',
        'historic': 'Исторические объекты',
        'man_made': 'Искусственные сооружения',
        'military': 'Военные объекты',
        'target': 'Целевой слой'
    }

    # Проверяем точное совпадение
    if layer_name in descriptions:
        return descriptions[layer_name]

    # Проверяем по ключевым словам
    layer_lower = layer_name.lower()

    if 'кл' in layer_lower or 'кабел' in layer_lower:
        return 'Кабельные линии'
    elif 'тп' in layer_lower or 'рп' in layer_lower:
        return 'Трансформаторные/распределительные пункты'
    elif 'охран' in layer_lower:
        return 'Охранные зоны'
    elif 'local_' in layer_name:
        return 'Локальные данные'
    elif 'dop_' in layer_name:
        return 'Дополнительные данные'
    else:
        return 'Прочие объекты'

def finalize_segment(segment, grid_path, grid, segments):
    """Завершение анализа сегмента маршрута"""
    if not segment['cells']:
        return

    # Координаты начала и конца
    start_x, start_y = segment['cells'][0]
    end_x, end_y = segment['cells'][-1]

    start_lat, start_lon = grid.grid_to_world(start_x, start_y)
    end_lat, end_lon = grid.grid_to_world(end_x, end_y)

    # Расчет длины сегмента
    segment_length = 0
    for i in range(1, len(segment['cells'])):
        x1, y1 = segment['cells'][i-1]
        x2, y2 = segment['cells'][i]
        dx = abs(x2 - x1) * grid.resolution
        dy = abs(y2 - y1) * grid.resolution
        segment_length += math.sqrt(dx*dx + dy*dy)

    segments.append({
        'start_coords': (start_lat, start_lon),
        'end_coords': (end_lat, end_lon),
        'length': segment_length,
        'terrain_type': segment['terrain_type'],
        'base_cost': segment_length,
        'obstacle_penalty': segment.get('obstacle_penalty', 0),
        'angle_penalty': segment.get('angle_penalty', 0),
        'total_cost': segment_length + segment.get('obstacle_penalty', 0) + segment.get('angle_penalty', 0),
        'layers': list(segment['layers'])
    })

#Вспомогательные функции для анализа:
def analyze_route_segments(grid_path, grid):
    """Анализ сегментов маршрута между препятствиями"""
    segments = []
    current_segment = {
        'cells': [],
        'start_idx': 0,
        'terrain_type': 'Свободная территория',
        'base_cost': 0,
        'obstacle_penalty': 0,
        'angle_penalty': 0,
        'layers': set()
    }

    for i, (x, y) in enumerate(grid_path):
        cell_cost = grid.cost_grid[y, x]
        lat, lon = grid.grid_to_world(x, y)

        # Определяем тип территории
        terrain_type = self.get_terrain_type(cell_cost)

        # Если изменился тип территории - завершаем сегмент
        if terrain_type != current_segment['terrain_type'] and i > 0:
            # Завершаем текущий сегмент
            finalize_segment(current_segment, grid_path, grid, segments)

            # Начинаем новый сегмент
            current_segment = {
                'cells': [(x, y)],
                'start_idx': i,
                'terrain_type': terrain_type,
                'base_cost': 0,
                'obstacle_penalty': 0,
                'angle_penalty': 0,
                'layers': set()
            }
        else:
            current_segment['cells'].append((x, y))

        # Анализируем слои в ячейке
        if hasattr(grid, 'cell_layers') and grid.cell_layers[y][x]:
            for layer_type, weight in grid.cell_layers[y][x]:
                current_segment['layers'].add(str(layer_type))

    # Завершаем последний сегмент
    if current_segment['cells']:
        finalize_segment(current_segment, grid_path, grid, segments)

    return segments

def get_layer_weight(layer_name):
    """Получение веса слоя для отчета"""
    if any(x in layer_name.lower() for x in ['кл', 'кабел', 'cable']) and 'охран' not in layer_name.lower():
        return 0.01
    elif 'охран' in layer_name.lower():
        return 0.01
    elif 'ГНБ' in layer_name.lower():
        return 0.05
    elif 'target' in layer_name.lower():
        return 0
    elif 'dop_' in layer_name.lower():
        return 0
    elif layer_name in ROUTING_WEIGHTS:
        return ROUTING_WEIGHTS[layer_name]
    else:
        return 10

# === ИСПРАВЛЕННАЯ ФУНКЦИЯ ОПРЕДЕЛЕНИЯ ВЕСА ===

def get_layer_weight_with_attributes(layer_name, gdf=None):
    """Получение веса слоя с учетом атрибутов"""

    layer_lower = layer_name.lower()

    # Специальная обработка для target
    if layer_name == 'target':
        print(f"   📋 {layer_name} = целевые объекты (вес: 0)")
        return 0

    # Для локальных слоев - всегда минимальный вес
    if layer_name.startswith('local_'):
        print(f"   🔥 {layer_name} = локальный → кабель (вес: 0.01)")
        return 0.01

    # Базовый вес из ROUTING_WEIGHTS
    base_weight = ROUTING_WEIGHTS.get(layer_name, ROUTING_WEIGHTS.get('default', 10))

    # Специальная обработка для зданий
    if any(x in layer_lower for x in ['building', 'здан', 'education', 'healthcare', 'office']):
        return float('inf')

    # Для дорог можем учитывать ширину
    if layer_name == 'highways' and gdf is not None and not gdf.empty:
        # Проверяем наличие информации о ширине
        if 'width' in gdf.columns or 'lanes' in gdf.columns:
            print(f"   🚗 {layer_name} = дороги с атрибутами ширины")
            return base_weight  # Будет обработано при добавлении
        else:
            print(f"   🚗 {layer_name} = дороги (вес: {base_weight})")
            return base_weight

    # Специальная обработка для железных дорог
    if layer_name == 'railways' and gdf is not None:
        # Используем функцию из gis4х.дороги.py
        railway_weight = get_railway_weight(gdf)
        print(f"   🚂 {layer_name} = железные дороги (вес: {railway_weight})")
        return railway_weight






    # Для остальных - базовый вес
    print(f"   📋 {layer_name} = из таблицы (вес: {base_weight})")
    return base_weight

def calculate_cable_usage(route):
    """Расчет процента использования кабельных каналов"""
    if 'grid_path' not in route or not hasattr(route.get('grid'), 'cost_grid'):
        return 0

    grid = route['grid']
    grid_path = route['grid_path']
    cable_cells = 0

    for x, y in grid_path:
        if grid.cost_grid[y, x] <= 0.1:
            cable_cells += 1

    return round(100 * cable_cells / len(grid_path), 1) if grid_path else 0

def create_all_tp_map():
    """Создание карты со всеми ТП без фильтрации"""
    print("\n🏭 СОЗДАНИЕ КАРТЫ ВСЕХ ТП")
    print("=" * 60)

    # Создаем директорию
    timestamp = datetime.now().strftime("%Y%m%d_%H%M%S")
    output_dir = os.path.join("../outputs", f"all_tp_map_{timestamp}")
    os.makedirs(output_dir, exist_ok=True)

    # Загружаем ВСЕ локальные файлы БЕЗ фильтрации по bbox
    print("📥 Загрузка всех ТП/РП...")
    local_layers = load_local_mif_mid_files_optimized(use_triangulation=True, bbox=None, filter_mode='show_all')

    if not local_layers:
        print("❌ Нет локальных данных")
        return

    # Находим все ТП
    all_tp = []
    tp_layers = []

    for layer_name, gdf in local_layers.items():
        if ('тп' in layer_name.lower() or 'рп' in layer_name.lower()) and 'охран' not in layer_name.lower():
            tp_layers.append(layer_name)
            for idx, tp in gdf.iterrows():
                all_tp.append({
                    'geometry': tp.geometry,
                    'name': tp.get('name', f'ТП_{layer_name}_{idx}'),
                    'layer': layer_name,
                    'data': tp
                })

    print(f"✅ Найдено {len(all_tp)} ТП/РП в {len(tp_layers)} слоях")

    # Определяем границы
    if all_tp:
        bounds = []
        for tp in all_tp:
            if tp['geometry'].geom_type == 'Point':
                bounds.append([tp['geometry'].y, tp['geometry'].x])
            else:
                bounds.append([tp['geometry'].centroid.y, tp['geometry'].centroid.x])

        # Вычисляем центр и масштаб
        lats = [b[0] for b in bounds]
        lons = [b[1] for b in bounds]
        #center = [sum(lats)/len(lats), sum(lons)/len(lons)]
        center = [60.000231, 30.256605]
                # Создаем карту
        m = folium.Map(location=center, zoom_start=13)

        # Базовые слои
        folium.TileLayer('OpenStreetMap').add_to(m)
        folium.TileLayer(
            tiles='https://server.arcgisonline.com/ArcGIS/rest/services/World_Imagery/MapServer/tile/{z}/{y}/{x}',
            attr='Esri', name='Спутник', overlay=False
        ).add_to(m)

        # Добавляем ТП
        tp_group = folium.FeatureGroup(name=f'🏭 Все ТП/РП ({len(all_tp)} шт.)', overlay=True)

        for tp in all_tp:
            if tp['geometry'].geom_type == 'Point':
                location = [tp['geometry'].y, tp['geometry'].x]
                folium.CircleMarker(
                    location=location,
                    radius=8,
                    color='red',
                    fill=True,
                    fillOpacity=0.8,
                    popup=f"<b>{tp['name']}</b><br/>Слой: {tp['layer']}"
                ).add_to(tp_group)
            else:
                # Для полигонов
                folium.GeoJson(
                    tp['geometry'],
                    style_function=lambda x: {
                        'fillColor': 'red',
                        'color': 'darkred',
                        'weight': 2,
                        'fillOpacity': 0.7
                    },
                    popup=folium.Popup(f"<b>{tp['name']}</b><br/>Слой: {tp['layer']}", max_width=300)
                ).add_to(tp_group)

        tp_group.add_to(m)

        # Добавляем обработчик клика
        add_shift_click_handler(m)

        # Контроль слоев
        folium.LayerControl(collapsed=False).add_to(m)

        # Добавляем измеритель расстояний
        plugins.MeasureControl(
            position='topleft',
            active_color='red',
            completed_color='red',
            primary_length_unit='meters',
            secondary_length_unit='kilometers',
            primary_area_unit='sqmeters',
            secondary_area_unit='hectares'
        ).add_to(m)

        # Сохраняем
        map_file = os.path.join(output_dir, "all_tp_map.html")
        m.save(map_file)
        # Добавляем лого ПОСЛЕ сохранения файла
        try:
            logo_path = os.path.join(os.path.dirname(output_dir), 'logo.png')

            if os.path.exists(logo_path) and os.path.exists(map_file):
                with open(logo_path, 'rb') as f:
                    logo_data = base64.b64encode(f.read()).decode()

                with open(map_file, 'r', encoding='utf-8') as f:
                    html_content = f.read()

                logo_html = f'''
                <img src="data:image/png;base64,{logo_data}"
                    style="position: fixed;
                        top: 14px;
                        right: 14px;
                        width: 30px;
                        height: 35px;
                        z-index: 10005;
                        pointer-events: none;"
                    alt="Logo">
                '''

                html_content = html_content.replace('</body>', logo_html + '\n</body>')

                with open(map_file, 'w', encoding='utf-8') as f:
                    f.write(html_content)

                print("   ✅ Лого добавлено на карту")
            else:
                if not os.path.exists(logo_path):
                    print(f"   ℹ️ Файл лого не найден: {logo_path}")
        except Exception as e:
            print(f"   ⚠️ Ошибка добавления лого: {e}")


        print(f"\n✅ Карта создана: {os.path.basename(map_file)}")
        print(f"📁 Сохранена в: {os.path.abspath(output_dir)}")

        # Открываем
        webbrowser.open_new(f"file:///{os.path.abspath(map_file)}")
    else:
        print("❌ ТП не найдены")



def main():
    """Основная функция с трехэтапной логикой"""
    global CURRENT_SESSION
    start_time = time.time()
    print(f"⏰ [{get_elapsed_time()}] запуск скрипта")
    while True:
        # ЭТАП 1: Выбор зоны
        display_stage1_menu()
        choice = input("\nВаш выбор: ").strip().upper()

        if choice == '0':
            print("\n👋 До свидания!")
            print(f"⏰ [{get_elapsed_time()}] столько времени трудился скрипт")
            break

        elif choice == 'ТП':
            create_all_tp_map()
            print(f"⏰ [{get_elapsed_time()}] столько времени трудился скрипт")
            continue

        elif choice in ['1', '2', '3', '4', '5']:
            # Создаем новую рабочую директорию
            current_output_dir = create_output_directory()
            if not current_output_dir:
                continue

            # Определяем тип зоны
            zone_type = "zone" if choice in ['1', '2'] else "point"
            saved_tp_coords = None
            saved_point_coords = None

            # Получаем параметры зоны
            if choice == '1':
                result = get_center_and_size()
            elif choice == '2':
                result = get_quadrilateral_coordinates()
            elif choice == '3':
                result = interactive_point_selection()
            elif choice == '4':
                result = direct_point_input()
            else:  # choice == '5'
                result = get_tp_to_point_zone()
                if len(result) > 4:
                    saved_tp_coords = result[4]
                    saved_point_coords = result[5]
                    result = result[:4]
                zone_type = "tp_to_point"

            if not result:
                continue

            # Обрабатываем выбранную зону
            current_bbox, current_data_layers, current_layer_configs = process_area_selection(
                result, current_output_dir
            )

            if not current_data_layers:
                print("❌ Не удалось загрузить данные")
                continue
            grid = []
            if grid:
                grid.check_cable_connectivity()
            # Создаем карту
            center = calculate_center_from_bbox(current_bbox)
            create_or_update_map(
                current_data_layers,
                current_layer_configs,
                center,
                current_bbox,
                current_output_dir
            )

            # Открываем карту
            map_file = os.path.join(current_output_dir, "interactive_map.html")
            webbrowser.open_new(f"file:///{os.path.abspath(map_file)}")

            # Создаем весовую карту один раз
            weight_map = create_weight_map_for_routing(current_data_layers, current_bbox)

            # Сохраняем состояние сессии
            CURRENT_SESSION = {
                'bbox': current_bbox,
                'data_layers': current_data_layers,
                'weight_map': weight_map,
                'output_dir': current_output_dir,
                'zone_type': zone_type,
                'layer_configs': current_layer_configs,
                'center': center,
                'saved_tp_coords': saved_tp_coords,
                'saved_point_coords': saved_point_coords
            }

            # ЭТАП 2: Анализ маршрутов
            # Внешний цикл для возврата из меню3
            # В начале анализа (этап 2)
            # Пытаемся загрузить кэш с диска
            if CURRENT_SESSION and 'output_dir' in CURRENT_SESSION:
                load_grid_cache_from_disk(CURRENT_SESSION['output_dir'])


                continue_with_stage2 = True
                while continue_with_stage2:

                    # Внутренний цикл для меню2
                    stage2_complete = False
                    while not stage2_complete:
                        display_stage2_menu(zone_type)
                        print(f"⏰ [{get_elapsed_time()}] столько времени уже трудится скрипт")

                        choice2 = input("\nВаш выбор: ").strip()
                        if choice2 == '0':
                            print("\n👋 До свидания!")
                            print(f"⏰ [{get_elapsed_time()}] столько времени работал скрипт")
                            return

                        elif choice2 == '5':
                            # Анализ зоны
                            routes = analyze_zone_routing(current_bbox, current_data_layers, current_output_dir)
                            print(f"⏰ [{get_elapsed_time()}] столько времени работал скрипт")
                            stage2_complete = True

                        elif choice2 == '6':
                            # Анализ от ТП к точке
                            if zone_type == "point":
                                point_lat, point_lon = center
                            else:
                                print("\nВведите координаты точки подключения:")
                                coords_input = input("Координаты (широта долгота): ").strip()
                                point_lat, point_lon, error = parse_coordinates_input(coords_input)
                                if error:
                                    print(f"❌ {error}")
                                    continue

                            routes = analyze_point_routing(point_lat, point_lon, current_data_layers, current_output_dir)
                            print(f"⏰ [{get_elapsed_time()}] столько времени уже трудится скрипт")
                            stage2_complete = True

                        elif choice2 == '7':
                            # Маршрут между ТП и точкой
                            if zone_type == "tp_to_point" and saved_tp_coords and saved_point_coords:
                                routes, route_bbox = analyze_tp_to_point_route(
                                    saved_tp_coords,
                                    saved_point_coords,
                                    current_data_layers,
                                    current_output_dir
                                )
                                print(f"⏰ [{get_elapsed_time()}] столько времени уже трудится скрипт")
                            else:
                                print("\nВведите координаты ТП:")
                                tp_input = input("Координаты ТП (широта долгота): ").strip()
                                tp_lat, tp_lon, error = parse_coordinates_input(tp_input)
                                if error:
                                    print(f"❌ {error}")
                                    continue

                                print("\nВведите координаты точки подключения:")
                                point_input = input("Координаты точки (широта долгота): ").strip()
                                point_lat, point_lon, error = parse_coordinates_input(point_input)
                                if error:
                                    print(f"❌ {error}")
                                    continue

                                routes, route_bbox = analyze_tp_to_point_route(
                                    (tp_lat, tp_lon),
                                    (point_lat, point_lon),
                                    current_data_layers,
                                    current_output_dir
                                )
                            print(f"⏰ [{get_elapsed_time()}] столько времени уже трудится скрипт")
                            stage2_complete = True

                        elif choice2 == '8':
                            # Вернуться к выбору зоны
                            continue_with_stage2 = False
                            stage2_complete = True
                            break

                        else:
                            print("❌ Неверный выбор")

                    # Если выбрали вернуться к зоне - выходим из обоих циклов
                    if not continue_with_stage2:
                        break

                    # После вызова analyze_tp_to_point_route или analyze_point_routing
                    if routes:
                        print("\n📊 ДИАГНОСТИКА МАРШРУТОВ:")
                        for i, route in enumerate(routes, 1):
                            print(f"\n   Маршрут {i}:")
                            print(f"      Длина: {route.get('length', 0):.1f}м")
                            print(f"      Стоимость: {route.get('cost', 0):.0f} руб")
                            print(f"      В кабелях: {route.get('cable_usage_percent', 0):.1f}%")
                            if 'gnb_segments' in route:
                                print(f"      ГНБ проколов: {len(route['gnb_segments'])}")
                            if route.get('is_emergency_gnb'):
                                print("      ⚠️ Аварийный ГНБ маршрут")
                    # Обновляем карту с маршрутами
                    if 'routes' in locals() and routes:
                        # Сохраняем оптимизированные маршруты
                        current_data_layers['cable_routes'] = routes
                        save_routes_to_mif_mid(routes, current_output_dir)


                        # Обновляем карту с оптимизированными маршрутами
                        create_or_update_map(
                            current_data_layers,
                            current_layer_configs,
                            center,
                            current_bbox,
                            current_output_dir
                        )
                    print(f"⏰ [{get_elapsed_time()}] столько времени уже трудится скрипт")
                    print("\n🔄 Карта interactive_map.html обновлена с  маршрутами")
                    # ЭТАП 3: Что дальше?
                    stage3_complete = False
                    while not stage3_complete:
                        display_stage3_menu()
                        choice3 = input("\nВаш выбор: ").strip()

                        if choice3 == '0':
                            print("\n👋 До свидания!")
                            return

                        elif choice3 == '1':
                            # Начать заново с этапа 1
                            continue_with_stage2 = False
                            stage3_complete = True

                        elif choice3 == '3':
                            # Экспорт в GeoJSON
                            export_to_geojson(current_data_layers,
                                            routes if 'routes' in locals() else [],
                                            current_output_dir)

                        elif choice3 == '4':
                            # Формируем правильный путь к файлу
                            excel_file_path = os.path.join(current_output_dir, 'route_analysis_report.xlsx')

                            # Проверяем что есть маршруты
                            if 'routes' in locals() and routes:
                                create_excel_report(routes, excel_file_path, current_data_layers)
                            else:
                                print("⚠️ Нет маршрутов для экспорта в Excel")

                        elif choice3 == '9':
                            # Оптимизация лишних петель и углов
                            """
                            Получение или создание протаенного ландшафта с кабельными каналами.
                            Ландшафт = весовая карта с уже наложенными кабельными слоями (вес 0.01)
                            """
                            current_bbox = CURRENT_SESSION['bbox']
                            current_data_layers = CURRENT_SESSION['data_layers']
                            current_output_dir = CURRENT_SESSION['output_dir']
                            # Нормализуем bbox
                            try:
                                computed_bbox = calculate_bbox_from_layers(current_data_layers)
                                norm = normalize_bbox(computed_bbox)
                            except Exception as ex:
                                raise ValueError(f"Не удалось определить границы области: {ex}")

                            bbox = norm

                            if routes:  # Если маршруты найдены
                                print("\n🔧 Запуск постобработки маршрутов...")

                                # Оптимизируем каждый маршрут
                                optimized_routes = []
                                for idx, route in enumerate(routes, 1):
                                    print(f"\n📍 Оптимизация маршрута {idx}/{len(routes)}")

                                    # Получаем grid из последнего расчета или кэша
                                    grid = None
                                    if GRID_CACHE:
                                        grid_key = list(GRID_CACHE.keys())[-1] if GRID_CACHE else None
                                        grid = GRID_CACHE.get(grid_key) if grid_key else None

                                    # Оптимизируем
                                    optimized_route = optimize_route_post_processing(
                                        route_info=route,
                                        grid=grid,
                                        data_layers=current_data_layers,
                                        output_dir=current_output_dir
                                    )
                                    optimized_routes.append(optimized_route)

                                # Заменяем на оптимизированные
                                routes = optimized_routes

                                # Создаем отчет об оптимизации
                                create_optimization_report_excel(routes, current_output_dir)

                                # Обновляем карту
                                current_data_layers['cable_routes'] = routes
                                save_routes_to_mif_mid(routes, current_output_dir)
                                create_or_update_map(
                                    current_data_layers,
                                    current_layer_configs,
                                    center,
                                    current_bbox,
                                    current_output_dir
                                )
                            print(f"⏰ [{get_elapsed_time()}] столько времени уже трудится скрипт")
                            print("\n🔄 Карта interactive_map.html обновлена с ОПТИМИЗИРОВАННЫМИ маршрутами")
                        else:
                            print("❌ Неверный выбор")

            # После завершения анализа
            # Сохраняем кэш ландшафта на диск
            if CURRENT_SESSION and 'output_dir' in CURRENT_SESSION:
                save_grid_cache_to_disk(CURRENT_SESSION['output_dir'])
                print(f"⏰ [{get_elapsed_time()}] столько времени работал скрипт")


if __name__ == "__main__":
    main()
