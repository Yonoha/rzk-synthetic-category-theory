# Homotopy pullbacks of equivalent cospans

A map between cospans of types induces a map between their homotopy
pullback types. Its path first compares the left leg with its image,
then applies the middle map to the original path, and then compares the
image of the right leg with the target right leg. If all three corner
maps are equivalences, the result is an equivalence. This is the
type-level pullback comparison used for the equivalence of looped
squares in Cnossen, *Stable Homotopy Theory and Higher Algebra*,
Definition 1.3.13 and Theorem 4.2.2.

```rzk
#lang rzk-1

#section homotopy-pullback-equivalences

#variables L R W LL RR WW : U
#variable f : L → W
#variable g : R → W
#variable ff : LL → WW
#variable gg : RR → WW
#variable left : L → LL
#variable right : R → RR
#variable middle : W → WW
#variable left-path : (l : L) → ff (left l) = middle (f l)
#variable right-path : (r : R) → middle (g r) = gg (right r)

#def map-fiber-of-cospan uses (L R W LL RR WW f g ff gg left right middle left-path right-path)
  ( r : R)
  ( (l , p) : fib L W f (g r))
  : fib LL WW ff (gg (right r))
  :=
    ( left l
    , concat WW (ff (left l)) (middle (g r)) (gg (right r))
        (concat WW (ff (left l)) (middle (f l)) (middle (g r))
          (left-path l) (ap W WW (f l) (g r) middle p))
        (right-path r))

#def map-homotopy-pullback-of-cospans
  uses (L R W LL RR WW f g ff gg left right middle left-path right-path)
  ( (r , fiber-point) : Σ (r : R) , fib L W f (g r))
  : Σ (r' : RR) , fib LL WW ff (gg r')
  := (right r , map-fiber-of-cospan r fiber-point)

#def is-equiv-map-fiber-of-equivalent-cospan
  uses (L R W LL RR WW f g ff gg left right middle left-path right-path)
  ( left-equiv : is-equiv L LL left)
  ( middle-equiv : is-equiv W WW middle)
  ( r : R)
  : is-equiv (fib L W f (g r)) (fib LL WW ff (gg (right r))) (map-fiber-of-cospan r)
  :=
    let span-map : map-of-maps L W f LL WW ff := ((left , middle) , left-path) in
    let mid := fib LL WW ff (middle (g r)) in
    let out := fib LL WW ff (gg (right r)) in
    let postconcat := total-map LL
      (\ l → ff l = middle (g r))
      (\ l → ff l = gg (right r))
      (\ l p → concat WW (ff l) (middle (g r)) (gg (right r)) p (right-path r)) in
    let postconcat-equiv :=
      is-equiv-total-is-equiv-fiberwise LL
        (\ l → ff l = middle (g r))
        (\ l → ff l = gg (right r))
        (\ l p → concat WW (ff l) (middle (g r)) (gg (right r)) p (right-path r))
        (\ l → second (equiv-postconcat WW (ff l) (middle (g r)) (gg (right r)) (right-path r))) in
    is-equiv-comp (fib L W f (g r)) mid out
      (map-of-fibers-map-of-maps L W f LL WW ff span-map (g r))
      (is-equiv-map-of-fibers-is-equiv-map-of-maps L W f LL WW ff span-map left-equiv middle-equiv (g r))
      postconcat postconcat-equiv

#def is-equiv-map-homotopy-pullback-of-equivalent-cospans
  uses (L R W LL RR WW f g ff gg left right middle left-path right-path)
  ( left-equiv : is-equiv L LL left)
  ( right-equiv : is-equiv R RR right)
  ( middle-equiv : is-equiv W WW middle)
  : is-equiv (Σ (r : R) , fib L W f (g r)) (Σ (r' : RR) , fib LL WW ff (gg r'))
      map-homotopy-pullback-of-cospans
  :=
    pull-up-equiv-is-homotopy-cartesian
      R (\ r → fib L W f (g r)) RR (\ r' → fib LL WW ff (gg r'))
      right map-fiber-of-cospan
      (is-equiv-map-fiber-of-equivalent-cospan left-equiv middle-equiv)
      right-equiv

#end homotopy-pullback-equivalences
```
