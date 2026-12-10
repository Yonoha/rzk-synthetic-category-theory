# Paths in homotopy pullbacks

A path between two points in a homotopy pullback can be constructed
from paths between the two legs and a compatible square of paths at
the common target. The constructed path has the supplied components.
This is the path calculation for comparing actual representable cones
in Cnossen, *Stable Homotopy Theory and Higher Algebra*, Exercise
1.3.11 and Definition 1.3.13.

```rzk
#lang rzk-1

#section homotopy-pullback-paths

#variables L R W : U
#variable f : L → W
#variable g : R → W
#variable u0 : L
#variable v0 : R
#variable p0 : f u0 = g v0

#def compatible-homotopy-pullback-leg-paths uses (L R W f g u0 v0 p0)
  ( u1 : L)
  ( v1 : R)
  ( u : u0 = u1)
  ( v : v0 = v1)
  ( p1 : f u1 = g v1)
  : U
  :=
    concat W (f u0) (g v0) (g v1) p0 (ap R W v0 v1 g v) =
      concat W (f u0) (f u1) (g v1) (ap L W u0 u1 f u) p1

#def homotopy-pullback-path-with-leg-paths uses (L R W f g u0 v0 p0)
  ( u1 : L)
  ( v1 : R)
  ( u : u0 = u1)
  ( v : v0 = v1)
  ( p1 : f u1 = g v1)
  : U
  :=
    let pullback := Σ (a : R) , fib L W f (g a) in
    let point0 : pullback := (v0 , (u0 , p0)) in
    let point1 : pullback := (v1 , (u1 , p1)) in
    Σ (p : point0 = point1) ,
      product
        (ap pullback L point0 point1 (\ (_ , (b , _)) → b) p = u)
        (ap pullback R point0 point1 (\ (a , _) → a) p = v)

#def construct-homotopy-pullback-path-with-leg-paths uses (L R W f g u0 v0 p0)
  ( u1 : L)
  ( v1 : R)
  ( u : u0 = u1)
  ( v : v0 = v1)
  ( p1 : f u1 = g v1)
  ( compatible : compatible-homotopy-pullback-leg-paths u1 v1 u v p1)
  : homotopy-pullback-path-with-leg-paths u1 v1 u v p1
  :=
    let both-refl : (p : f u0 = g v0) →
      compatible-homotopy-pullback-leg-paths u0 v0 refl refl p →
      homotopy-pullback-path-with-leg-paths u0 v0 refl refl p :=
      \ p square →
        let p-eq : p0 = p :=
          concat (f u0 = g v0) p0 (concat W (f u0) (f u0) (g v0) refl p) p
            square (left-unit-concat W (f u0) (g v0) p) in
        ind-path (f u0 = g v0) p0
          (\ p' _ → homotopy-pullback-path-with-leg-paths u0 v0 refl refl p')
          (refl , (refl , refl)) p p-eq in
    let left-refl := ind-path R v0
      (\ v' v-path → (p : f u0 = g v') →
        compatible-homotopy-pullback-leg-paths u0 v' refl v-path p →
        homotopy-pullback-path-with-leg-paths u0 v' refl v-path p)
      both-refl in
    let all-leg-paths := ind-path L u0
      (\ u' u-path → (v' : R) → (v-path : v0 = v') → (p : f u' = g v') →
        compatible-homotopy-pullback-leg-paths u' v' u-path v-path p →
        homotopy-pullback-path-with-leg-paths u' v' u-path v-path p)
      left-refl in
    all-leg-paths u1 u v1 v p1 compatible

#end homotopy-pullback-paths
```
