# The flattening lemma for homotopy pushouts

A family over a homotopy pushout induces a span of dependent sums.
The homotopy pushout of that span is equivalent to the total type of
the family. This is the flattening lemma for pushouts.
See [Rijke, Lecture 14](https://pages.jh.edu/rrynasi1/NewFoundations4Math/Literature/HoTT/Rijke2018IntroductionToHomotopyTypeTheory.pdf#page=157).

## The dependent universal property

```rzk
#lang rzk-1

#def dependent-action-for-path-constructor
  ( X : U)
  ( D : X → U)
  ( f : (x : X) → D x)
  ( x y : X)
  ( p : x = y)
  : transport-for-path-constructor X D x y p (f x) = f y
  :=
    ind-path X x
      (\ z q → transport-for-path-constructor X D x z q (f x) = f z)
      refl y p

#def pathover-of-dependent-pointwise-equality
  ( X : U)
  ( D : X → U)
  ( f g : (x : X) → D x)
  ( x y : X)
  ( p : x = y)
  ( at-x : f x = g x)
  ( at-y : f y = g y)
  ( commutes :
    concat (D y) (transport-for-path-constructor X D x y p (f x)) (f y) (g y)
      (dependent-action-for-path-constructor X D f x y p) at-y =
    concat (D y) (transport-for-path-constructor X D x y p (f x))
      (transport-for-path-constructor X D x y p (g x)) (g y)
      (ap (D x) (D y) (f x) (g x) (transport-for-path-constructor X D x y p) at-x)
      (dependent-action-for-path-constructor X D g x y p))
  : transport-for-path-constructor X (\ z → f z = g z) x y p at-x = at-y
  :=
    ind-path X x
      (\ y' p' → (at-y' : f y' = g y') →
        let tr : D x → D y' := transport-for-path-constructor X D x y' p' in
        (concat (D y') (tr (f x)) (f y') (g y')
          (dependent-action-for-path-constructor X D f x y' p') at-y' =
        concat (D y') (tr (f x)) (tr (g x)) (g y') (ap (D x) (D y') (f x) (g x) tr at-x)
          (dependent-action-for-path-constructor X D g x y' p')) →
        transport-for-path-constructor X (\ z → f z = g z) x y' p' at-x = at-y')
      (\ at-y' square →
        let Path : U := f x = g x in
        let with-unit : Path := concat (D x) (f x) (f x) (g x) refl at-y' in
        let by-id : Path := ap (D x) (D x) (f x) (g x) (identity (D x)) at-x in
        triple-concat Path at-x by-id with-unit at-y'
          (rev Path by-id at-x (ap-id (D x) (f x) (g x) at-x))
          (rev Path with-unit by-id square)
          (left-unit-concat (D x) (f x) (g x) at-y'))
      y p at-y commutes

#section dependent-pushout-cocones

#variables A L R : U
#variable left : A → L
#variable right : A → R

#def pushout-vertex uses (A L R left right) : U := homotopy-pushout A L R left right
#def pushout-left-map uses (A L R left right) : L → pushout-vertex := pushout-left A L R left right
#def pushout-right-map uses (A L R left right) : R → pushout-vertex := pushout-right A L R left right

#variable D : pushout-vertex → U

#def dependent-pushout-cocones uses (A L R left right D) : U :=
  Σ (g : (r : R) → D (pushout-right-map r)) ,
  Σ (f : (l : L) → D (pushout-left-map l)) ,
  (a : A) → transport-for-path-constructor pushout-vertex D (pushout-left-map (left a))
    (pushout-right-map (right a)) (pushout-glue A L R left right a) (f (left a)) = g (right a)

#def restrict-to-dependent-pushout-cocone uses (A L R left right D)
  ( h : (w : pushout-vertex) → D w)
  : dependent-pushout-cocones
  :=
    (\ r → h (pushout-right-map r) , (\ l → h (pushout-left-map l) , \ a →
      dependent-action-for-path-constructor pushout-vertex D h
        (pushout-left-map (left a)) (pushout-right-map (right a)) (pushout-glue A L R left right a)))

#def assemble-dependent-pushout-cocone uses (A L R left right D)
  ( (g , (f , h)) : dependent-pushout-cocones)
  : (w : pushout-vertex) → D w
  := ind-homotopy-pushout A L R left right D f g h

#def equiv-restrict-to-dependent-pushout-cocone uses (A L R left right D)
  ( funext : FunExt)
  : Equiv ((w : pushout-vertex) → D w) dependent-pushout-cocones
  :=
    let Q : U := pushout-vertex in
    let l : L → Q := pushout-left-map in
    let r : R → Q := pushout-right-map in
    let glue := pushout-glue A L R left right in
    let eta-map : (k : (w : Q) → D w) →
      assemble-dependent-pushout-cocone (restrict-to-dependent-pushout-cocone k) = k :=
      \ k →
        let k' : (w : Q) → D w := assemble-dependent-pushout-cocone (restrict-to-dependent-pushout-cocone k) in
        let C : Q → U := \ w → k' w = k w in
        let along := \ (a : A) → dependent-action-for-path-constructor Q D k (l (left a)) (r (right a)) (glue a) in
        let path-case : (a : A) → transport-for-path-constructor Q C (l (left a)) (r (right a)) (glue a) refl = refl :=
          \ a →
            let x : Q := l (left a) in
            let y : Q := r (right a) in
            let p := glue a in
            let tr : D x → D y := transport-for-path-constructor Q D x y p in
            let action-k := along a in
            let action-k' := dependent-action-for-path-constructor Q D k' x y p in
            let beta-path := compute-ind-homotopy-pushout-pushout-glue A L R left right D
              (\ z → k (l z)) (\ z → k (r z)) along a in
            let Path : U := tr (k x) = k y in
            let with-unit : Path := concat (D y) (tr (k x)) (tr (k x)) (k y) refl action-k in
            pathover-of-dependent-pointwise-equality Q D k' k x y p refl refl
              (concat Path action-k' action-k with-unit beta-path
                (rev Path with-unit action-k (left-unit-concat (D y) (tr (k x)) (k y) action-k))) in
        eq-htpy funext Q D k' k
          (ind-homotopy-pushout A L R left right C (\ _ → refl) (\ _ → refl) path-case) in
    let eta-cocone : (c : dependent-pushout-cocones) →
      restrict-to-dependent-pushout-cocone (assemble-dependent-pushout-cocone c) = c :=
      \ (g , (f , h)) →
        let agree : A → U := \ a →
          transport-for-path-constructor Q D (l (left a)) (r (right a)) (glue a) (f (left a)) = g (right a) in
        let induced : (a : A) → agree a := \ a →
          dependent-action-for-path-constructor Q D (ind-homotopy-pushout A L R left right D f g h)
            (l (left a)) (r (right a)) (glue a) in
        ap ((a : A) → agree a) dependent-pushout-cocones induced h (\ eq → (g , (f , eq)))
          (eq-htpy funext A agree induced h
            (compute-ind-homotopy-pushout-pushout-glue A L R left right D f g h)) in
    (restrict-to-dependent-pushout-cocone ,
      ((assemble-dependent-pushout-cocone , eta-map) , (assemble-dependent-pushout-cocone , eta-cocone)))

#end dependent-pushout-cocones
```

## Flattening a family over a pushout

```rzk
#def pair-path-for-constructor-transport
  ( X : U)
  ( C : X → U)
  ( x y : X)
  ( p : x = y)
  ( u : C x)
  : (x , u) =_{total-type X C} (y , transport-for-path-constructor X C x y p u)
  :=
    ind-path X x
      (\ z q → (x , u) =_{total-type X C} (z , transport-for-path-constructor X C x z q u))
      refl y p

#def equiv-function-pathover-and-pointwise-path
  ( funext : FunExt)
  ( X S : U)
  ( C : X → U)
  ( x y : X)
  ( p : x = y)
  ( f : C x → S)
  ( g : C y → S)
  : Equiv (transport-for-path-constructor X (\ z → C z → S) x y p f = g)
      ((u : C x) → f u = g (transport-for-path-constructor X C x y p u))
  :=
    ind-path X x
      (\ z q → (h : C z → S) →
        Equiv (transport-for-path-constructor X (\ w → C w → S) x z q f = h)
          ((u : C x) → f u = h (transport-for-path-constructor X C x z q u)))
      (\ h → equiv-FunExt funext (C x) (\ _ → S) f h)
      y p g

#def pointwise-action-on-transported-pair
  ( funext : FunExt)
  ( X S : U)
  ( C : X → U)
  ( x y : X)
  ( p : x = y)
  ( k : total-type X C → S)
  ( u : C x)
  : let k-curried : (w : X) → C w → S := \ w v → k (w , v) in
    first (equiv-function-pathover-and-pointwise-path funext X S C x y p (k-curried x) (k-curried y))
      (dependent-action-for-path-constructor X (\ w → C w → S) k-curried x y p) u =
    ap (total-type X C) S (x , u) (y , transport-for-path-constructor X C x y p u)
      k (pair-path-for-constructor-transport X C x y p u)
  :=
    let k-curried : (w : X) → C w → S := \ w v → k (w , v) in
    ind-path X x
      (\ z q →
        first (equiv-function-pathover-and-pointwise-path funext X S C x z q (k-curried x) (k-curried z))
          (dependent-action-for-path-constructor X (\ w → C w → S) k-curried x z q) u =
        ap (total-type X C) S (x , u) (z , transport-for-path-constructor X C x z q u)
          k (pair-path-for-constructor-transport X C x z q u))
      refl y p

#def is-equiv-from-precomposition-tests
  ( X Y : U)
  ( f : X → Y)
  ( precomp-equiv : (S : U) → is-equiv (Y → S) (X → S) (\ k x → k (f x)))
  : is-equiv X Y f
  :=
    let to-X : is-equiv (Y → X) (X → X) (\ k x → k (f x)) := precomp-equiv X in
    let g : Y → X := first (second to-X) (identity X) in
    let gf-id : (\ (x : X) → g (f x)) = identity X := second (second to-X) (identity X) in
    let fg : Y → Y := \ y → f (g y) in
    let precomp : (Y → Y) → X → Y := \ h x → h (f x) in
    let agree-after-precomp : precomp fg = precomp (identity Y) :=
      ap (X → X) (X → Y) (\ x → g (f x)) (identity X) (\ h x → f (h x)) gf-id in
    let full :=
      equiv-ap-is-equiv (Y → Y) (X → Y) precomp (precomp-equiv Y) fg (identity Y) in
    let fg-id : fg = identity Y := first (first (second full)) agree-after-precomp in
    ((g , htpy-eq X (\ _ → X) (\ x → g (f x)) (identity X) gf-id) ,
      (g , htpy-eq Y (\ _ → Y) fg (identity Y) fg-id))

#section pushout-flattening

#variables A L R : U
#variable left : A → L
#variable right : A → R
#variable C : pushout-vertex A L R left right → U

#def flattening-left uses (A L R left right C) : U :=
  total-type L (\ l → C (pushout-left A L R left right l))

#def flattening-right uses (A L R left right C) : U :=
  total-type R (\ r → C (pushout-right A L R left right r))

#def flattening-span uses (A L R left right C) : U :=
  total-type A (\ a → C (pushout-left A L R left right (left a)))

#def flattening-span-left uses (A L R left right C) : flattening-span → flattening-left :=
  \ (a , u) → (left a , u)

#def flattening-span-right uses (A L R left right C) : flattening-span → flattening-right :=
  \ (a , u) →
    (right a , transport-for-path-constructor (pushout-vertex A L R left right) C
      (pushout-left A L R left right (left a)) (pushout-right A L R left right (right a))
      (pushout-glue A L R left right a) u)

#def flattened-pushout uses (A L R left right C) : U :=
  homotopy-pushout flattening-span flattening-left flattening-right flattening-span-left flattening-span-right

#def flattening-left-to-total uses (A L R left right C)
  : flattening-left → total-type (pushout-vertex A L R left right) C
  := \ (l , u) → (pushout-left A L R left right l , u)

#def flattening-right-to-total uses (A L R left right C)
  : flattening-right → total-type (pushout-vertex A L R left right) C
  := \ (r , u) → (pushout-right A L R left right r , u)

#def flattening-path-to-total uses (A L R left right C)
  ( (a , u) : flattening-span)
  : flattening-left-to-total (flattening-span-left (a , u)) =
    flattening-right-to-total (flattening-span-right (a , u))
  :=
    pair-path-for-constructor-transport (pushout-vertex A L R left right) C
      (pushout-left A L R left right (left a)) (pushout-right A L R left right (right a))
      (pushout-glue A L R left right a) u

#def flattening-comparison uses (A L R left right C)
  : flattened-pushout → total-type (pushout-vertex A L R left right) C
  :=
    rec-homotopy-pushout flattening-span flattening-left flattening-right flattening-span-left flattening-span-right
      (total-type (pushout-vertex A L R left right) C)
      flattening-left-to-total flattening-right-to-total flattening-path-to-total

#def equiv-flattening-cocones uses (A L R left right C)
  ( funext : FunExt)
  ( S : U)
  : Equiv
      (dependent-pushout-cocones A L R left right (\ w → C w → S))
      (homotopy-pushout-cocones flattening-span flattening-left flattening-right
        flattening-span-left flattening-span-right S)
  :=
    let Q : U := pushout-vertex A L R left right in
    let l : L → Q := pushout-left A L R left right in
    let r : R → Q := pushout-right A L R left right in
    let D : Q → U := \ w → C w → S in
    let Fs : U := (x : L) → D (l x) in
    let Gs : U := (y : R) → D (r y) in
    let Paths : Gs → Fs → U := \ g f → (a : A) →
      transport-for-path-constructor Q D (l (left a)) (r (right a))
        (pushout-glue A L R left right a) (f (left a)) = g (right a) in
    let Points : Gs → Fs → U := \ g f → ((a , u) : flattening-span) →
      f (left a) u = g (right a) (second (flattening-span-right (a , u))) in
    let convert : (g : Gs) → (f : Fs) → Equiv (Paths g f) (Points g f) := \ g f →
      let P : A → U := \ a →
        transport-for-path-constructor Q D (l (left a)) (r (right a))
          (pushout-glue A L R left right a) (f (left a)) = g (right a) in
      let fiber : A → U := \ a → C (l (left a)) in
      let family : (a : A) → fiber a → U := \ a u →
        f (left a) u = g (right a) (second (flattening-span-right (a , u))) in
      let P' : A → U := \ a → (u : fiber a) → family a u in
      equiv-comp (Paths g f) ((a : A) → P' a) (Points g f)
        (equiv-function-equiv-family funext A P P' (\ a →
          equiv-function-pathover-and-pointwise-path funext Q S C (l (left a)) (r (right a))
            (pushout-glue A L R left right a) (f (left a)) (g (right a))))
        (inv-equiv (Points g f) ((a : A) → P' a) (equiv-dependent-curry A fiber family)) in
    let Raw : U := dependent-pushout-cocones A L R left right D in
    let Mid : U := Σ (g : Gs) , Σ (f : Fs) , Points g f in
    let Out : U := homotopy-pushout-cocones flattening-span flattening-left flattening-right
      flattening-span-left flattening-span-right S in
    let first-step : Equiv Raw Mid :=
      total-equiv-family-of-equiv Gs (\ g → Σ (f : Fs) , Paths g f) (\ g → Σ (f : Fs) , Points g f)
        (\ g → total-equiv-family-of-equiv Fs (Paths g) (Points g) (convert g)) in
    let finish : Mid → Out := \ (g , (f , h)) → (\ (y , u) → g y u , (\ (x , u) → f x u , h)) in
    let split : Out → Mid := \ (g , (f , h)) → (\ y u → g (y , u) , (\ x u → f (x , u) , h)) in
    equiv-comp Raw Mid Out first-step (finish , ((split , \ _ → refl) , (split , \ _ → refl)))

#def equiv-maps-from-flattening-total-and-cocones uses (A L R left right C)
  ( funext : FunExt)
  ( S : U)
  : Equiv
      (total-type (pushout-vertex A L R left right) C → S)
      (homotopy-pushout-cocones flattening-span flattening-left flattening-right
        flattening-span-left flattening-span-right S)
  :=
    let Q : U := pushout-vertex A L R left right in
    let D : Q → U := \ w → C w → S in
    equiv-triple-comp
      (total-type Q C → S) ((w : Q) → D w) (dependent-pushout-cocones A L R left right D)
      (homotopy-pushout-cocones flattening-span flattening-left flattening-right flattening-span-left flattening-span-right S)
      (equiv-dependent-curry Q C (\ _ _ → S))
      (equiv-restrict-to-dependent-pushout-cocone A L R left right D funext)
      (equiv-flattening-cocones funext S)

#def flattening-comparison-respects-cocone uses (A L R left right C)
  ( funext : FunExt)
  ( S : U)
  ( k : total-type (pushout-vertex A L R left right) C → S)
  : restrict-to-pushout-cocone flattening-span flattening-left flattening-right flattening-span-left
      flattening-span-right S (\ w → k (flattening-comparison w)) =
    first (equiv-maps-from-flattening-total-and-cocones funext S) k
  :=
    let Q : U := pushout-vertex A L R left right in
    let T : U := total-type Q C in
    let U' : U := flattened-pushout in
    let incl-left := pushout-left flattening-span flattening-left flattening-right flattening-span-left flattening-span-right in
    let incl-right := pushout-right flattening-span flattening-left flattening-right flattening-span-left flattening-span-right in
    let glue := pushout-glue flattening-span flattening-left flattening-right flattening-span-left flattening-span-right in
    let to-L := flattening-left-to-total in
    let to-R := flattening-right-to-total in
    let agrees : flattening-span → U := \ a → k (to-L (flattening-span-left a)) = k (to-R (flattening-span-right a)) in
    let image : (a : flattening-span) → agrees a := \ a →
      ap U' S (incl-left (flattening-span-left a)) (incl-right (flattening-span-right a))
        (\ w → k (flattening-comparison w)) (glue a) in
    let curried-image : (a : flattening-span) → agrees a := \ (a , u) →
      let x : Q := pushout-left A L R left right (left a) in
      let y : Q := pushout-right A L R left right (right a) in
      let p := pushout-glue A L R left right a in
      let D : Q → U := \ w → C w → S in
      let kc : (w : Q) → D w := \ w v → k (w , v) in
      first (equiv-function-pathover-and-pointwise-path funext Q S C x y p (kc x) (kc y))
        (dependent-action-for-path-constructor Q D kc x y p) u in
    let pointwise : (a : flattening-span) → image a = curried-image a := \ (a , u) →
      let span-point : flattening-span := (a , u) in
      let x : U' := incl-left (flattening-span-left span-point) in
      let y : U' := incl-right (flattening-span-right span-point) in
      let xT : T := to-L (flattening-span-left span-point) in
      let yT : T := to-R (flattening-span-right span-point) in
      let p := glue span-point in
      let path-image := ap U' T x y flattening-comparison p in
      let chosen-path := flattening-path-to-total span-point in
      let beta-path := compute-rec-homotopy-pushout-pushout-glue flattening-span flattening-left flattening-right
        flattening-span-left flattening-span-right T to-L to-R flattening-path-to-total span-point in
      let before-curry := ap T S xT yT k chosen-path in
      triple-concat (agrees span-point) (image span-point) (ap T S xT yT k path-image) before-curry
        (curried-image span-point)
        (ap-comp U' T S x y flattening-comparison k p)
        (ap-eq T S xT yT k path-image chosen-path beta-path)
        (rev (agrees span-point) (curried-image span-point) before-curry
          (pointwise-action-on-transported-pair funext Q S C
            (pushout-left A L R left right (left a)) (pushout-right A L R left right (right a))
            (pushout-glue A L R left right a) k u)) in
    ap ((a : flattening-span) → agrees a)
      (homotopy-pushout-cocones flattening-span flattening-left flattening-right flattening-span-left flattening-span-right S)
      image curried-image (\ h → (\ y → k (to-R y) , (\ x → k (to-L x) , h)))
      (eq-htpy funext flattening-span agrees image curried-image pointwise)

#def is-equiv-flattening-comparison uses (A L R left right C)
  ( funext : FunExt)
  : is-equiv flattened-pushout (total-type (pushout-vertex A L R left right) C) flattening-comparison
  :=
    let T : U := total-type (pushout-vertex A L R left right) C in
    is-equiv-from-precomposition-tests flattened-pushout T flattening-comparison (\ S →
      let X : U := T → S in
      let Y : U := flattened-pushout → S in
      let Z : U := homotopy-pushout-cocones flattening-span flattening-left flattening-right
        flattening-span-left flattening-span-right S in
      let restrict := equiv-restrict-to-pushout-cocone funext flattening-span flattening-left flattening-right
        flattening-span-left flattening-span-right S in
      let compare := equiv-maps-from-flattening-total-and-cocones funext S in
      let precomp : X → Y := \ k w → k (flattening-comparison w) in
      is-equiv-right-factor X Y Z precomp (first restrict) (second restrict)
        (is-equiv-homotopy X Z (\ k → first restrict (precomp k)) (first compare)
          (flattening-comparison-respects-cocone funext S) (second compare)))

#end pushout-flattening
```
