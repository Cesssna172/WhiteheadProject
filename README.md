# Теорема Уайтхеда на Lean 4

**Полная теорема доказана** для CW-комплексов в определении
`TopCat.CWComplex` из Mathlib. Единственная прямая библиотечная зависимость —
Mathlib. Вспомогательные топологические леммы написаны в этом проекте;
Tau Ceti и готовая формализация Уайтхеда не импортируются и не перенесены.

## Итоговое утверждение

В `Whitehead/Theorem.lean` доказано:

```lean
theorem Whitehead.whitehead
    {X Y : TopCat}
    (cX : TopCat.CWComplex X) (cY : TopCat.CWComplex Y)
    (f : C(X, Y)) (hf : Whitehead.IsWeakHomotopyEquivalence f) :
    Whitehead.IsHomotopyEquivalence f
```

Заключение означает существование непрерывного `g : C(Y, X)` и обеих
гомотопий `g ∘ f ~ id_X`, `f ∘ g ~ id_Y`. Определение `whiteheadEquiv`
строит настоящий объект `ContinuousMap.HomotopyEquiv X Y`; его прямое
отображение равно исходному `f`.

Слабая эквивалентность определяется биекцией настоящих компонент путевой
связности `ZerothHomotopy` и индуцированных отображений настоящих кубических
групп `Mathlib.HomotopyGroup (Fin (n+1))` во всех положительных степенях
и во всех точках исходного пространства. Связность и непустота не предполагаются.
Дополнительных предположений о подъёмах, гомотопических классах или наличии
обратного отображения у итоговой теоремы нет.

Используется категориальное определение CW-комплекса из
`Mathlib.Topology.CWComplex.Abstract.Basic`: последовательное приклеивание
дисков по границам и колимит скелетов. Это стандартная клеточная конструкция.
Отдельный мост к структурам из `CWComplex.Classical` или к реализациям
симплициальных комплексов в данный проект не включён.

## Схема доказательства и файлы

1. `HomotopyGroups`, `LoopComponents`, `PathClasses`, `WeakLoopLifting`:
   функториальность групп, компоненты пространств петель и подъём классов путей.
2. `MappingPath`, `MappingPathLifting`, `MappingFiber`, `FiberLoops`:
   факторизация через пространство путей; слои непусты, линейно связны,
   их положительные гомотопические группы тривиальны.
3. `CellCylinder`, `CellExtension`, `DiskExtension`, `CubeExtension`,
   `BoxBoundary`, `BoxExtension`, `RelativeBallLifting`, `RelativeDiskLifting`:
   явные ретракции цилиндров, продолжение и относительный подъём гомотопий.
4. `OpenCollapse`, `CubeSphere`, `SphereClasses`, `ConeExtension`, `FiberExtension`:
   переход от кубических петель к обычным евклидовым сферам и продолжение
   отображений границ дисков внутрь канонического гомотопического слоя.
5. `DiskLifting`, `CellularLifting`, `CellularSurjectivity`:
   из слабой эквивалентности выводится подъём относительно всех границ дисков;
   он распространяется на CW-комплексы и даёт правую гомотопическую обратную.
6. `RadialTransport`, `BoxDiskLifting`, `VerticalPaths`:
   вся граница цилиндра диска отождествляется с границей диска следующей
   размерности; подъёмы CW-отображения гомотопны внутри слоёв.
7. `Theorem`: построение левой гомотопической обратной и итоговая теорема.

Общие теоремы Mathlib о сохранении подъёмов при копроизведениях, склейках
и трансфинитной композиции используются как категориальная инфраструктура.
Теорема Уайтхеда из абстрактной теории модельных категорий не используется.

`HomotopyClasses` также содержит независимый алгебраический критерий через
гомотопические классы; основной итоговый результат доказывается прямым
построением обеих гомотопий.

## Версии и воспроизведение

- Lean `leanprover/lean4:v4.36.0`.
- Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.

В новой копии с установленным Elan:

```powershell
lake update
lake exe cache get Mathlib.Topology.Homotopy.HomotopyGroup Mathlib.Topology.CWComplex.Abstract.Basic Mathlib.CategoryTheory.SmallObject.TransfiniteCompositionLifting Mathlib.Topology.Compactification.OnePoint.Sphere Mathlib.Analysis.Normed.Module.Ball.Homeomorph Mathlib.Analysis.Normed.Module.FiniteDimension Mathlib.Tactic.Linarith
./verify.ps1
```

`verify.ps1` собирает проект, запускает `#print axioms` для всех перечисленных
именованных объявлений и проверяет допустимый набор аксиомных зависимостей.
Для регенерации списка после изменения исходников:

```powershell
python verification/generate_audit.py
```

`verification/build.txt` — журнал полной сборки;
`verification/axioms.txt` — результат аудита;
`verification/declarations.json` — имена и позиции объявлений.
Исходники не содержат пропусков доказательства или собственных аксиом.

В данной рабочей среде `.lake/packages` является ссылкой на ранее скачанный
кэш зависимостей в `HurewiczProject`. Сам HurewiczProject не импортируется.
Архив исходников не содержит `.lake` и восстанавливает зависимости по манифесту.
