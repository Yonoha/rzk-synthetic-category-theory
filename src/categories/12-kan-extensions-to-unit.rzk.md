# Kan extensions to the terminal type

For $! : A\to 1$, both comma types over the unique point are
$\sum_{a:A}\operatorname{hom}_1(\ast,\ast)$. Inserting the identity
is initial and final, since the second factor is contractible and
section restriction is evaluation on that factor. Consequently
$\operatorname{Ran}_{!}F$ evaluates to a limit of $F$ and
$\operatorname{Lan}_{!}F$ evaluates to a colimit of $F$. Restriction
of the (co)cone gives the (co)unit of the adjunction on the nose.

```rzk
#lang rzk-1

#def is-equiv-evaluate-on-contractible-type
  ( funext : FunExt)
  ( X : U)
  ( is-contr-X : is-contr X)
  ( x : X)
  ( P : X → U)
  : is-equiv ((z : X) → P z) (P x) (\ s → s x)
  :=
    let p : (z : X) → x = z := all-elements-equal-is-contr X is-contr-X x in
    let extend : P x → (z : X) → P z := \ v z → transport X P x z (p z) v in
    ( ( extend
      , \ s → eq-htpy funext X P (extend (s x)) s
        (\ z → ind-path X x (\ y q → transport X P x y q (s x) = s y) refl z (p z)))
    , ( extend
      , \ v → ap (x = x) (P x) (p x) refl (\ q → transport X P x x q v)
        (all-paths-equal-is-contr X is-contr-X x x (p x) refl)))

#def is-equiv-restrict-to-unit-comma-identities
  ( funext : FunExt)
  ( extext : ExtExt)
  ( A : U)
  ( P : (Σ (_ : A) , hom Unit unit unit) → U)
  : is-equiv ((s : Σ (_ : A) , hom Unit unit unit) → P s) ((a : A) → P (a , id-hom Unit unit))
      (\ section a → section (a , id-hom Unit unit))
  :=
    let H : U := hom Unit unit unit in
    let ident : H := id-hom Unit unit in
    let K : U := Σ (_ : A) , H in
    let paths : is-contr (unit = unit) :=
      (refl , \ p → all-paths-equal-is-contr Unit is-contr-Unit unit unit refl p) in
    let arrows : is-contr H :=
      is-contr-equiv-is-contr (unit = unit) H
        (hom-eq Unit unit unit , is-discrete-Unit extext unit unit) paths in
    second (equiv-comp ((s : K) → P s) ((a : A) → (z : H) → P (a , z))
        ((a : A) → P (a , ident))
        (equiv-dependent-curry A (\ _ → H) (\ a z → P (a , z)))
        (equiv-function-equiv-family funext A (\ a → (z : H) → P (a , z)) (\ a → P (a , ident))
          (\ a → (\ s → s ident , is-equiv-evaluate-on-contractible-type funext H arrows ident (\ z → P (a , z))))))

#section kan-to-unit

#variables A C : U
#variable funext : FunExt
#variable extext : ExtExt
#variable segal-C : is-segal C
#def to-unit
  : A → Unit
  := \ _ → unit

#variable limits : (F : A → C) → (b : Unit) →
  limit (comma-under A Unit to-unit b) C (right-kan-comma-diagram A Unit C to-unit F b)
#variable colimits : (F : A → C) → (b : Unit) →
  colimit (comma-over A Unit to-unit b) C (left-kan-comma-diagram A Unit C to-unit F b)

#def limit-from-right-kan-to-unit uses (funext extext segal-C limits)
  ( F : A → C)
  : limit A C F
  :=
    limit-restriction-is-initial extext A (comma-under A Unit to-unit unit) C segal-C
      (\ a → (a , id-hom Unit unit)) (right-kan-comma-diagram A Unit C to-unit F unit)
      (\ P _ → is-equiv-restrict-to-unit-comma-identities funext extext A P)
      (right-kan-pointwise-limit A Unit C to-unit funext segal-C limits F unit)

#def right-kan-to-unit-apex uses (funext extext segal-C limits)
  ( F : A → C)
  : first (first (limit-from-right-kan-to-unit F)) = pointwise-right-kan A Unit C to-unit limits F unit
  := refl

#def right-kan-to-unit-cone uses (funext extext segal-C limits)
  ( F : A → C)
  : second (first (limit-from-right-kan-to-unit F)) = right-kan-counit A Unit C to-unit funext segal-C limits F
  := refl

#def colimit-from-left-kan-to-unit uses (funext extext segal-C colimits)
  ( F : A → C)
  : colimit A C F
  :=
    colimit-restriction-is-final extext A (comma-over A Unit to-unit unit) C segal-C
      (\ a → (a , id-hom Unit unit)) (left-kan-comma-diagram A Unit C to-unit F unit)
      (\ P _ → is-equiv-restrict-to-unit-comma-identities funext extext A P)
      (left-kan-pointwise-colimit A Unit C to-unit funext segal-C colimits F unit)

#def left-kan-to-unit-apex uses (funext extext segal-C colimits)
  ( F : A → C)
  : first (first (colimit-from-left-kan-to-unit F)) = pointwise-left-kan A Unit C to-unit colimits F unit
  := refl

#def left-kan-to-unit-cocone uses (funext extext segal-C colimits)
  ( F : A → C)
  : second (first (colimit-from-left-kan-to-unit F)) = left-kan-unit A Unit C to-unit funext segal-C colimits F
  := refl

#end kan-to-unit
```
