# Beck–Chevalley comparisons

Let $u : A \to B$ and $u' : A' \to B'$ be the vertical maps of a square
with horizontal maps $f : A' \to A$ and $g : B' \to B$. A path
$u(f(a')) = g(u'(a'))$ specifies its commutativity at each $a' : A'$.
The induced maps of comma types transport an endpoint of the image under
$g$ of the defining arrow. The right mate is adjoint to the restricted
counit with its source transported along that path. The left mate is
adjoint to the restricted unit with its target transported along it.

For the left comparison, see the transpose-of-the-unit construction in
[Gratzer–Weinberger–Buchholtz, v4, §5.5](https://arxiv.org/pdf/2501.13229v4#page=35).
Here the coefficient type is any Segal type with the specified comma
colimits, and the square is supplied with pointwise paths. The right
construction uses comma limits and transposes the counit.

```rzk
#lang rzk-1

#def eq-from-equivalence-image
  ( X Y : U)
  ( e : Equiv X Y)
  ( x x' : X)
  ( same-image : first e x = first e x')
  : x = x'
  :=
    let inverse : Y → X := first (inv-equiv X Y e) in
    concat X x (inverse (first e x)) x'
      (rev X (inverse (first e x)) x (inv-equiv-cancel X Y e x))
      (concat X (inverse (first e x)) (inverse (first e x')) x'
        (ap Y X (first e x) (first e x') inverse same-image)
        (inv-equiv-cancel X Y e x'))

#def evaluate-backward-transport-of-under-arrow
  ( B : U)
  ( x y : B)
  ( path : x = y)
  ( P : B → U)
  ( legs : (b : B) → hom B b x → P b)
  : legs y (transport-rev B (hom B y) x y path (id-hom B y))
    = transport B P x y path (legs x (id-hom B x))
  :=
    ind-path B x
      (\ b p → legs b (transport-rev B (hom B b) x b p (id-hom B b))
        = transport B P x b p (legs x (id-hom B x)))
      refl y path

#def evaluate-backward-transport-of-over-arrow
  ( B : U)
  ( x y : B)
  ( path : x = y)
  ( P : B → U)
  ( legs : (b : B) → hom B x b → P b)
  : legs y (transport-rev B (\ b → hom B b y) x y path (id-hom B y))
    = transport B P x y path (legs x (id-hom B x))
  :=
    ind-path B x
      (\ b p → legs b (transport-rev B (\ k → hom B k b) x b p (id-hom B b))
        = transport B P x b p (legs x (id-hom B x)))
      refl y path

#def ap-hom-is-iso-arrow
  ( X C : U)
  ( is-segal-X : is-segal X)
  ( is-segal-C : is-segal C)
  ( F : X → C)
  ( x y : X)
  ( h : hom X x y)
  ( iso-h : is-iso-arrow X is-segal-X x y h)
  : is-iso-arrow C is-segal-C (F x) (F y) (ap-hom X C F x y h)
  :=
    let preserve-comp :
      (a b c : X) → (f : hom X a b) → (g : hom X b c) →
      comp-is-segal C is-segal-C (F a) (F b) (F c)
        (ap-hom X C F a b f) (ap-hom X C F b c g)
      = ap-hom X C F a c (comp-is-segal X is-segal-X a b c f g) :=
      \ a b c f g →
        uniqueness-comp-is-segal C is-segal-C (F a) (F b) (F c)
          (ap-hom X C F a b f) (ap-hom X C F b c g)
          (ap-hom X C F a c (comp-is-segal X is-segal-X a b c f g))
          (\ t → F (witness-comp-is-segal X is-segal-X a b c f g t)) in
    let r : hom X y x := first (first iso-h) in
    let s : hom X y x := first (second iso-h) in
    ( ( ap-hom X C F y x r
      , concat (hom C (F x) (F x))
          (comp-is-segal C is-segal-C (F x) (F y) (F x) (ap-hom X C F x y h) (ap-hom X C F y x r))
          (ap-hom X C F x x (comp-is-segal X is-segal-X x y x h r)) (id-hom C (F x))
          (preserve-comp x y x h r)
          (ap (hom X x x) (hom C (F x) (F x))
            (comp-is-segal X is-segal-X x y x h r) (id-hom X x) (ap-hom X C F x x)
            (second (first iso-h))))
    , ( ap-hom X C F y x s
      , concat (hom C (F y) (F y))
          (comp-is-segal C is-segal-C (F y) (F x) (F y) (ap-hom X C F y x s) (ap-hom X C F x y h))
          (ap-hom X C F y y (comp-is-segal X is-segal-X y x y s h)) (id-hom C (F y))
          (preserve-comp y x y s h)
          (ap (hom X y y) (hom C (F y) (F y))
            (comp-is-segal X is-segal-X y x y s h) (id-hom X y) (ap-hom X C F y y)
            (second (second iso-h)))))

#section beck-chevalley-square

#variables A A' B B' : U
#variable u : A → B
#variable u' : A' → B'
#variable f : A' → A
#variable g : B' → B
#variable square : (a' : A') → u (f a') = g (u' a')

#def beck-chevalley-comma-under uses (f g square)
  ( b' : B')
  : comma-under A' B' u' b' → comma-under A B u (g b')
  :=
    \ (a', s) →
      ( f a'
      , transport-rev B (hom B (g b')) (u (f a')) (g (u' a')) (square a')
        (ap-hom B' B g b' (u' a') s))

#def beck-chevalley-comma-over uses (f g square)
  ( b' : B')
  : comma-over A' B' u' b' → comma-over A B u (g b')
  :=
    \ (a', s) →
      ( f a'
      , transport-rev B (\ b → hom B b (g b')) (u (f a')) (g (u' a')) (square a')
        (ap-hom B' B g (u' a') b' s))

#variable C : U
#variable funext : FunExt
#variable is-segal-C : is-segal C
#variable is-segal-B' : is-segal B'
#variable limits-u : (F : A → C) → (b : B) →
  limit (comma-under A B u b) C (right-kan-comma-diagram A B C u F b)
#variable limits-u' : (F' : A' → C) → (b' : B') →
  limit (comma-under A' B' u' b') C (right-kan-comma-diagram A' B' C u' F' b')

#def right-beck-chevalley-source uses (u g limits-u)
  : (A → C) → B' → C
  := \ F b' → pointwise-right-kan A B C u limits-u F (g b')

#def right-beck-chevalley-target uses (A' u' f limits-u')
  : (A → C) → B' → C
  := \ F → pointwise-right-kan A' B' C u' limits-u' (\ a' → F (f a'))

#def restricted-right-kan-counit uses (B B' u u' f g square funext is-segal-C limits-u)
  ( F : A → C)
  : hom (A' → C) (\ a' → right-beck-chevalley-source F (u' a')) (\ a' → F (f a'))
  :=
    \ t a' →
      transport B (\ b → hom C (pointwise-right-kan A B C u limits-u F b) (F (f a')))
        (u (f a')) (g (u' a')) (square a')
        (\ s → right-kan-counit A B C u funext is-segal-C limits-u F s (f a')) t

#def right-beck-chevalley-component
  uses (A' B u u' f g square funext is-segal-C is-segal-B' limits-u limits-u')
  ( F : A → C)
  : hom (B' → C) (right-beck-chevalley-source F) (right-beck-chevalley-target F)
  :=
    let F' : A' → C := \ a' → F (f a') in
    let G' : B' → C := right-beck-chevalley-source F in
    first (is-transposing-adj-pointwise-right-kan A' B' C u' funext is-segal-B' is-segal-C limits-u' G' F')
      (restricted-right-kan-counit F)

#def right-beck-chevalley
  uses (A' B u u' f g square funext is-segal-C is-segal-B' limits-u limits-u')
  : hom ((A → C) → B' → C) right-beck-chevalley-source right-beck-chevalley-target
  := \ t F → right-beck-chevalley-component F t

#def right-beck-chevalley-restricted-cone
  uses (B u u' f g square funext is-segal-C limits-u)
  ( F : A → C)
  ( b' : B')
  : family-cone (comma-under A' B' u' b') C
      (right-kan-comma-diagram A' B' C u' (\ a' → F (f a')) b') (right-beck-chevalley-source F b')
  :=
    \ t p → second (first (right-kan-pointwise-limit A B C u funext is-segal-C limits-u F (g b'))) t
      (beck-chevalley-comma-under b' p)

#def right-beck-chevalley-represents-restricted-cone
  uses (B u u' f g square funext is-segal-C is-segal-B' limits-u limits-u')
  ( F : A → C)
  ( b' : B')
  : first (second (right-kan-representing-cone A' B' C u' funext is-segal-C limits-u'
        (\ a' → F (f a')) b') (right-beck-chevalley-source F b'))
      (\ t → right-beck-chevalley-component F t b')
    = right-beck-chevalley-restricted-cone F b'
  :=
    let F' : A' → C := \ a' → F (f a') in
    let G' : B' → C := right-beck-chevalley-source F in
    let K : B' → U := \ b → comma-under A' B' u' b in
    let Diagram : (b : B') → K b → C := right-kan-comma-diagram A' B' C u' F' in
    let comps : hom (B' → C) G' (right-beck-chevalley-target F) := right-beck-chevalley-component F in
    let H : A' → B' → U := \ a b → hom C (G' b) (F' a) in
    let actual : (a : A') → (b : B') → hom B' b (u' a) → H a b :=
      first (equiv-right-kan-hom-to-cone-legs A' B' C u' funext is-segal-C limits-u' F' G') comps in
    let restricted : (a : A') → (b : B') → hom B' b (u' a) → H a b :=
      \ a b s t → right-beck-chevalley-restricted-cone F b t (a , s) in
    let T : U := hom (B' → C) G' (right-beck-chevalley-target F) in
    let S : U := hom (A' → C) (\ a → G' (u' a)) F' in
    let components : U := (a : A') → H a (u' a) in
    let evaluate : Equiv S components :=
      equiv-components-nat-trans A' (\ _ → C) (\ a → G' (u' a)) F' in
    let transpose : Equiv T S :=
      equiv-right-kan-hom-to-restriction A' B' C u' funext is-segal-B' is-segal-C limits-u' F' G' in
    let counit' : S := restricted-right-kan-counit F in
    let counit-evaluation : (a : A') → first evaluate (first transpose comps) a = first evaluate counit' a :=
      \ a → ap S (H a (u' a)) (first transpose comps) counit'
        (\ α → first evaluate α a) (inv-equiv-cancel' T S transpose counit') in
    let match-at-identities : (a : A') → actual a (u' a) (id-hom B' (u' a))
        = restricted a (u' a) (id-hom B' (u' a)) :=
      \ a →
        concat (H a (u' a))
          (actual a (u' a) (id-hom B' (u' a))) (first evaluate (first transpose comps) a)
          (restricted a (u' a) (id-hom B' (u' a)))
          (rev (H a (u' a)) (first evaluate (first transpose comps) a)
            (actual a (u' a) (id-hom B' (u' a)))
            (ap components (H a (u' a)) (first evaluate (first transpose comps))
              (\ k → actual k (u' k) (id-hom B' (u' k))) (\ ks → ks a)
              (inv-equiv-cancel' S components evaluate (\ k → actual k (u' k) (id-hom B' (u' k))))))
          (concat (H a (u' a)) (first evaluate (first transpose comps) a) (first evaluate counit' a)
            (restricted a (u' a) (id-hom B' (u' a))) (counit-evaluation a)
            (rev (H a (u' a)) (restricted a (u' a) (id-hom B' (u' a))) (first evaluate counit' a)
              (evaluate-backward-transport-of-under-arrow B (u (f a)) (g (u' a)) (square a)
                (\ b → hom C (pointwise-right-kan A B C u limits-u F b) (F' a))
                (right-kan-limit-leg A B C u funext is-segal-C limits-u F (f a))))) in
    let match-at-arrows : (a : A') → actual a = restricted a :=
      \ a → eq-from-equivalence-image
        ((b : B') → hom B' b (u' a) → H a b) (H a (u' a))
        ( contra-evid B' (u' a) (H a)
        , contra-yoneda-lemma funext B' is-segal-B' (u' a) (H a)
          (right-kan-contravariant-hom-family B' C is-segal-C G' (F' a)))
        (actual a) (restricted a) (match-at-identities a) in
    eq-natural-transformations-from-components funext (K b') C
      (constant (K b') C (G' b')) (Diagram b')
      (first (second (right-kan-representing-cone A' B' C u' funext is-segal-C limits-u' F' b') (G' b'))
        (\ t → comps t b'))
      (right-beck-chevalley-restricted-cone F b')
      (\ (a, s) → ap ((b : B') → hom B' b (u' a) → H a b) (H a b')
        (actual a) (restricted a) (\ legs → legs b' s) (match-at-arrows a))

#variable colimits-u : (F : A → C) → (b : B) →
  colimit (comma-over A B u b) C (left-kan-comma-diagram A B C u F b)
#variable colimits-u' : (F' : A' → C) → (b' : B') →
  colimit (comma-over A' B' u' b') C (left-kan-comma-diagram A' B' C u' F' b')

#def left-beck-chevalley-source uses (A' u' f colimits-u')
  : (A → C) → B' → C
  := \ F → pointwise-left-kan A' B' C u' colimits-u' (\ a' → F (f a'))

#def left-beck-chevalley-target uses (u g colimits-u)
  : (A → C) → B' → C
  := \ F b' → pointwise-left-kan A B C u colimits-u F (g b')

#def restricted-left-kan-unit uses (B B' u u' f g square funext is-segal-C colimits-u)
  ( F : A → C)
  : hom (A' → C) (\ a' → F (f a')) (\ a' → left-beck-chevalley-target F (u' a'))
  :=
    \ t a' →
      transport B (\ b → hom C (F (f a')) (pointwise-left-kan A B C u colimits-u F b))
        (u (f a')) (g (u' a')) (square a')
        (\ s → left-kan-unit A B C u funext is-segal-C colimits-u F s (f a')) t

#def left-beck-chevalley-component
  uses (A' B u u' f g square funext is-segal-C is-segal-B' colimits-u colimits-u')
  ( F : A → C)
  : hom (B' → C) (left-beck-chevalley-source F) (left-beck-chevalley-target F)
  :=
    let F' : A' → C := \ a' → F (f a') in
    let G' : B' → C := left-beck-chevalley-target F in
    first (inv-equiv
      (hom (B' → C) (left-beck-chevalley-source F) G')
      (hom (A' → C) F' (\ a' → G' (u' a')))
      (is-transposing-adj-pointwise-left-kan A' B' C u' funext is-segal-B' is-segal-C colimits-u' F' G'))
      (restricted-left-kan-unit F)

#def left-beck-chevalley
  uses (A' B u u' f g square funext is-segal-C is-segal-B' colimits-u colimits-u')
  : hom ((A → C) → B' → C) left-beck-chevalley-source left-beck-chevalley-target
  := \ t F → left-beck-chevalley-component F t

#def left-beck-chevalley-restricted-cocone
  uses (B u u' f g square funext is-segal-C colimits-u)
  ( F : A → C)
  ( b' : B')
  : family-cocone (comma-over A' B' u' b') C
      (left-kan-comma-diagram A' B' C u' (\ a' → F (f a')) b') (left-beck-chevalley-target F b')
  :=
    \ t p → second (first (left-kan-pointwise-colimit A B C u funext is-segal-C colimits-u F (g b'))) t
      (beck-chevalley-comma-over b' p)

#def left-beck-chevalley-represents-restricted-cocone
  uses (B u u' f g square funext is-segal-C is-segal-B' colimits-u colimits-u')
  ( F : A → C)
  ( b' : B')
  : first (second (left-kan-representing-cocone A' B' C u' funext is-segal-C colimits-u'
        (\ a' → F (f a')) b') (left-beck-chevalley-target F b'))
      (\ t → left-beck-chevalley-component F t b')
    = left-beck-chevalley-restricted-cocone F b'
  :=
    let F' : A' → C := \ a' → F (f a') in
    let G' : B' → C := left-beck-chevalley-target F in
    let K : B' → U := \ b → comma-over A' B' u' b in
    let Diagram : (b : B') → K b → C := left-kan-comma-diagram A' B' C u' F' in
    let comps : hom (B' → C) (left-beck-chevalley-source F) G' := left-beck-chevalley-component F in
    let H : A' → B' → U := \ a b → hom C (F' a) (G' b) in
    let actual : (a : A') → (b : B') → hom B' (u' a) b → H a b :=
      first (equiv-left-kan-hom-to-cocone-legs A' B' C u' funext is-segal-C colimits-u' F' G') comps in
    let restricted : (a : A') → (b : B') → hom B' (u' a) b → H a b :=
      \ a b s t → left-beck-chevalley-restricted-cocone F b t (a , s) in
    let T : U := hom (B' → C) (left-beck-chevalley-source F) G' in
    let S : U := hom (A' → C) F' (\ a → G' (u' a)) in
    let components : U := (a : A') → H a (u' a) in
    let evaluate : Equiv S components :=
      equiv-components-nat-trans A' (\ _ → C) F' (\ a → G' (u' a)) in
    let transpose : Equiv T S :=
      equiv-left-kan-hom-to-restriction A' B' C u' funext is-segal-B' is-segal-C colimits-u' F' G' in
    let eta : S := restricted-left-kan-unit F in
    let unit-evaluation : (a : A') → first evaluate (first transpose comps) a = first evaluate eta a :=
      \ a → ap S (H a (u' a)) (first transpose comps) eta
        (\ α → first evaluate α a) (inv-equiv-cancel' T S transpose eta) in
    let match-at-identities : (a : A') → actual a (u' a) (id-hom B' (u' a))
        = restricted a (u' a) (id-hom B' (u' a)) :=
      \ a →
        concat (H a (u' a))
          (actual a (u' a) (id-hom B' (u' a))) (first evaluate (first transpose comps) a)
          (restricted a (u' a) (id-hom B' (u' a)))
          (rev (H a (u' a)) (first evaluate (first transpose comps) a)
            (actual a (u' a) (id-hom B' (u' a)))
            (ap components (H a (u' a)) (first evaluate (first transpose comps))
              (\ k → actual k (u' k) (id-hom B' (u' k))) (\ ks → ks a)
              (inv-equiv-cancel' S components evaluate (\ k → actual k (u' k) (id-hom B' (u' k))))))
          (concat (H a (u' a)) (first evaluate (first transpose comps) a) (first evaluate eta a)
            (restricted a (u' a) (id-hom B' (u' a))) (unit-evaluation a)
            (rev (H a (u' a)) (restricted a (u' a) (id-hom B' (u' a))) (first evaluate eta a)
              (evaluate-backward-transport-of-over-arrow B (u (f a)) (g (u' a)) (square a)
                (\ b → hom C (F' a) (pointwise-left-kan A B C u colimits-u F b))
                (left-kan-colimit-leg A B C u funext is-segal-C colimits-u F (f a))))) in
    let match-at-arrows : (a : A') → actual a = restricted a :=
      \ a → eq-from-equivalence-image
        ((b : B') → hom B' (u' a) b → H a b) (H a (u' a))
        ( evid B' (u' a) (H a)
        , yoneda-lemma funext B' is-segal-B' (u' a) (H a)
          (left-kan-covariant-hom-family B' C is-segal-C G' (F' a)))
        (actual a) (restricted a) (match-at-identities a) in
    eq-natural-transformations-from-components funext (K b') C
      (Diagram b') (constant (K b') C (G' b'))
      (first (second (left-kan-representing-cocone A' B' C u' funext is-segal-C colimits-u' F' b') (G' b'))
        (\ t → comps t b'))
      (left-beck-chevalley-restricted-cocone F b')
      (\ (a, s) → ap ((b : B') → hom B' (u' a) b → H a b) (H a b')
        (actual a) (restricted a) (\ legs → legs b' s) (match-at-arrows a))

```

## Initial and final comma comparisons

An initial map of indexing types takes the original limiting cone to a
limiting cone by restriction. The right mate lifts to the unique map
from that cone to the chosen limiting cone, and the projection to the
apices preserves the isomorphism. A final map of indexing types gives
the dual argument for the left mate.

```rzk
#variable extext : ExtExt

#def is-iso-right-beck-chevalley-at
  uses (B u u' f g square funext is-segal-C is-segal-B' limits-u limits-u' extext)
  ( F : A → C)
  ( b' : B')
  ( initial-comparison : is-initial-functor (comma-under A' B' u' b')
      (comma-under A B u (g b')) (beck-chevalley-comma-under b'))
  : is-iso-arrow C is-segal-C (right-beck-chevalley-source F b') (right-beck-chevalley-target F b')
      (\ t → right-beck-chevalley-component F t b')
  :=
    let J : U := comma-under A B u (g b') in
    let J' : U := comma-under A' B' u' b' in
    let diagram : J → C := right-kan-comma-diagram A B C u F (g b') in
    let diagram' : J' → C := right-kan-comma-diagram A' B' C u' (\ a' → F (f a')) b' in
    let x : C := right-beck-chevalley-source F b' in
    let y : C := right-beck-chevalley-target F b' in
    let h : hom C x y := \ t → right-beck-chevalley-component F t b' in
    let restricted : limit J' C diagram' :=
      limit-restriction-is-initial extext J' J C is-segal-C (beck-chevalley-comma-under b') diagram
        initial-comparison (right-kan-pointwise-limit A B C u funext is-segal-C limits-u F (g b')) in
    let chosen : limit J' C diagram' := limits-u' (\ a' → F (f a')) b' in
    let P : C → U := family-cone J' C diagram' in
    let contravariant-P : is-contravariant C P :=
      is-contravariant-family-cone-is-segal funext J' C is-segal-C diagram' in
    let pulled-leg : P x := contravariant-transport C x y h P contravariant-P (second (first chosen)) in
    let lifted : dhom C x y h P (second (first restricted)) (second (first chosen)) :=
      transport (P x) (\ p → dhom C x y h P p (second (first chosen)))
        pulled-leg (second (first restricted)) (right-beck-chevalley-represents-restricted-cone F b')
        (contravariant-lift C x y h P contravariant-P (second (first chosen))) in
    let cones : U := cone J' C diagram' in
    let segal-cones : is-segal cones := is-segal-cone-is-segal funext extext J' C is-segal-C diagram' in
    let cone-homs : U := hom cones (first restricted) (first chosen) in
    let cone-arrow : cone-homs := \ t → (h t , lifted t) in
    let cone-iso : Iso cones segal-cones (first restricted) (first chosen) :=
      iso-final cones segal-cones (first restricted) (first chosen) (second restricted) (second chosen) in
    let cone-arrow-is-iso : is-iso-arrow cones segal-cones (first restricted) (first chosen) cone-arrow :=
      transport cone-homs (is-iso-arrow cones segal-cones (first restricted) (first chosen))
        (first cone-iso) cone-arrow
        (all-elements-equal-is-contr cone-homs (second chosen (first restricted)) (first cone-iso) cone-arrow)
        (second cone-iso) in
    ap-hom-is-iso-arrow cones C segal-cones is-segal-C (\ (a, _) → a)
      (first restricted) (first chosen) cone-arrow cone-arrow-is-iso

#def is-iso-left-beck-chevalley-at
  uses (B u u' f g square funext is-segal-C is-segal-B' colimits-u colimits-u' extext)
  ( F : A → C)
  ( b' : B')
  ( final-comparison : is-final-functor (comma-over A' B' u' b')
      (comma-over A B u (g b')) (beck-chevalley-comma-over b'))
  : is-iso-arrow C is-segal-C (left-beck-chevalley-source F b') (left-beck-chevalley-target F b')
      (\ t → left-beck-chevalley-component F t b')
  :=
    let J : U := comma-over A B u (g b') in
    let J' : U := comma-over A' B' u' b' in
    let diagram : J → C := left-kan-comma-diagram A B C u F (g b') in
    let diagram' : J' → C := left-kan-comma-diagram A' B' C u' (\ a' → F (f a')) b' in
    let x : C := left-beck-chevalley-source F b' in
    let y : C := left-beck-chevalley-target F b' in
    let h : hom C x y := \ t → left-beck-chevalley-component F t b' in
    let restricted : colimit J' C diagram' :=
      colimit-restriction-is-final extext J' J C is-segal-C (beck-chevalley-comma-over b') diagram
        final-comparison (left-kan-pointwise-colimit A B C u funext is-segal-C colimits-u F (g b')) in
    let chosen : colimit J' C diagram' := colimits-u' (\ a' → F (f a')) b' in
    let P : C → U := family-cocone J' C diagram' in
    let covariant-P : is-covariant C P :=
      is-covariant-family-cone-is-segal funext J' C is-segal-C diagram' in
    let pushed-leg : P y := covariant-transport C x y h P covariant-P (second (first chosen)) in
    let lifted : dhom C x y h P (second (first chosen)) (second (first restricted)) :=
      transport (P y) (\ p → dhom C x y h P (second (first chosen)) p)
        pushed-leg (second (first restricted)) (left-beck-chevalley-represents-restricted-cocone F b')
        (second (first (covariant-P x y h (second (first chosen))))) in
    let cocones : U := cocone J' C diagram' in
    let segal-cocones : is-segal cocones := is-segal-cocone-is-segal funext extext J' C is-segal-C diagram' in
    let cocone-homs : U := hom cocones (first chosen) (first restricted) in
    let cocone-arrow : cocone-homs := \ t → (h t , lifted t) in
    let cocone-iso : Iso cocones segal-cocones (first chosen) (first restricted) :=
      iso-initial cocones segal-cocones (first chosen) (first restricted) (second chosen) (second restricted) in
    let cocone-arrow-is-iso : is-iso-arrow cocones segal-cocones (first chosen) (first restricted) cocone-arrow :=
      transport cocone-homs (is-iso-arrow cocones segal-cocones (first chosen) (first restricted))
        (first cocone-iso) cocone-arrow
        (all-elements-equal-is-contr cocone-homs (second chosen (first restricted)) (first cocone-iso) cocone-arrow)
        (second cocone-iso) in
    ap-hom-is-iso-arrow cocones C segal-cocones is-segal-C (\ (a, _) → a)
      (first chosen) (first restricted) cocone-arrow cocone-arrow-is-iso

#def is-iso-right-beck-chevalley
  uses (A' B u u' f g square funext is-segal-C is-segal-B' limits-u limits-u' extext)
  ( initial-comparisons : (b' : B') → is-initial-functor (comma-under A' B' u' b')
      (comma-under A B u (g b')) (beck-chevalley-comma-under b'))
  : is-iso-arrow ((A → C) → B' → C)
      ( is-segal-function-type funext (A → C) (\ _ → B' → C)
        (\ _ → is-segal-function-type funext B' (\ _ → C) (\ _ → is-segal-C)))
      right-beck-chevalley-source right-beck-chevalley-target right-beck-chevalley
  :=
    let segal-functors : is-segal (B' → C) :=
      is-segal-function-type funext B' (\ _ → C) (\ _ → is-segal-C) in
    second (iff-is-iso-pointwise-is-iso funext (A → C) (\ _ → B' → C) (\ _ → segal-functors)
      right-beck-chevalley-source right-beck-chevalley-target right-beck-chevalley)
      (\ F → second (iff-is-iso-pointwise-is-iso funext B' (\ _ → C) (\ _ → is-segal-C)
          (right-beck-chevalley-source F) (right-beck-chevalley-target F) (right-beck-chevalley-component F))
        (\ b' → is-iso-right-beck-chevalley-at F b' (initial-comparisons b')))

#def is-iso-left-beck-chevalley
  uses (A' B u u' f g square funext is-segal-C is-segal-B' colimits-u colimits-u' extext)
  ( final-comparisons : (b' : B') → is-final-functor (comma-over A' B' u' b')
      (comma-over A B u (g b')) (beck-chevalley-comma-over b'))
  : is-iso-arrow ((A → C) → B' → C)
      ( is-segal-function-type funext (A → C) (\ _ → B' → C)
        (\ _ → is-segal-function-type funext B' (\ _ → C) (\ _ → is-segal-C)))
      left-beck-chevalley-source left-beck-chevalley-target left-beck-chevalley
  :=
    let segal-functors : is-segal (B' → C) :=
      is-segal-function-type funext B' (\ _ → C) (\ _ → is-segal-C) in
    second (iff-is-iso-pointwise-is-iso funext (A → C) (\ _ → B' → C) (\ _ → segal-functors)
      left-beck-chevalley-source left-beck-chevalley-target left-beck-chevalley)
      (\ F → second (iff-is-iso-pointwise-is-iso funext B' (\ _ → C) (\ _ → is-segal-C)
          (left-beck-chevalley-source F) (left-beck-chevalley-target F) (left-beck-chevalley-component F))
        (\ b' → is-iso-left-beck-chevalley-at F b' (final-comparisons b')))

```

Synthetic Quillen A supplies initiality and finality from weak
contractibility of the corresponding comma types. In the right case we
test the types of arrows from an image of the comma comparison to a fixed
object. In the left case we test the types of arrows from a fixed object
to an image.

```rzk
#def is-iso-right-beck-chevalley-weakly-contractible-comma-over
  uses (A' B u u' f g square funext is-segal-C is-segal-B' limits-u limits-u' extext)
  ( weakly-contractible-comparisons : (b' : B') → (q : comma-under A B u (g b')) →
      is-weakly-contractible
        (comma-over (comma-under A' B' u' b') (comma-under A B u (g b')) (beck-chevalley-comma-under b') q))
  : is-iso-arrow ((A → C) → B' → C)
      ( is-segal-function-type funext (A → C) (\ _ → B' → C)
        (\ _ → is-segal-function-type funext B' (\ _ → C) (\ _ → is-segal-C)))
      right-beck-chevalley-source right-beck-chevalley-target right-beck-chevalley
  :=
    is-iso-right-beck-chevalley
      (\ b' → is-initial-functor-weakly-contractible-comma-over funext
        (comma-under A' B' u' b') (comma-under A B u (g b'))
        (beck-chevalley-comma-under b') (weakly-contractible-comparisons b'))

#def is-iso-left-beck-chevalley-weakly-contractible-comma-under
  uses (A' B u u' f g square funext is-segal-C is-segal-B' colimits-u colimits-u' extext)
  ( weakly-contractible-comparisons : (b' : B') → (q : comma-over A B u (g b')) →
      is-weakly-contractible
        (comma-under (comma-over A' B' u' b') (comma-over A B u (g b')) (beck-chevalley-comma-over b') q))
  : is-iso-arrow ((A → C) → B' → C)
      ( is-segal-function-type funext (A → C) (\ _ → B' → C)
        (\ _ → is-segal-function-type funext B' (\ _ → C) (\ _ → is-segal-C)))
      left-beck-chevalley-source left-beck-chevalley-target left-beck-chevalley
  :=
    is-iso-left-beck-chevalley
      (\ b' → is-final-functor-weakly-contractible-comma-under funext
        (comma-over A' B' u' b') (comma-over A B u (g b'))
        (beck-chevalley-comma-over b') (weakly-contractible-comparisons b'))

#end beck-chevalley-square
```
