# Direct composition at the two units

```rzk
#lang rzk-1

#section normalized-direct-loop-unit

#variable funext : FunExt
#variable extext : ExtExt
#variable A : U
#variable seg-A : is-segal A
#variable z : A
#variable zero-z : is-zero-object A z
#variable fibers : has-chosen-fibers extext A seg-A z zero-z
#variable x : A

#def explicit-chosen-composite-unit-loop-data
  uses (funext extext A seg-A z zero-z fibers x)
  : let O := looped-object-of-recovery extext A seg-A z zero-z fibers in
    let t := O x in
    let b := zero-morphism A seg-A z zero-z t x in
    let C := b = b in
    Σ (a0 : C) , Σ (a1 : C) , Σ (a2 : C) , Σ (raw : C) ,
      Σ (direct : a0 = a1) , Σ (original-unit : a1 = a2) , Σ (post-unit : a2 = raw) ,
      a0 = raw
  :=
    let O := looped-object-of-recovery extext A seg-A z zero-z fibers in
    let t := O x in
    let V := hom A x x in
    let W := hom A t t in
    let b := zero-morphism A seg-A z zero-z t x in
    let C := b = b in
    let raw := first (second (chosen-loop-square-from-fibers extext A seg-A z zero-z fibers x)) in
    let id := id-hom A x in
    let id-t := id-hom A t in
    let f := ap-hom A A O x x in
    let comp := comp-is-segal A seg-A x x x id id in
    let comp-t := comp-is-segal A seg-A t t t id-t id-t in
    let eval := first (equiv-hom-to-chosen-loop-path-at-test extext A seg-A z zero-z fibers t x) in
    let step := marked-action-of-original-arrow-at-loop-apex extext A seg-A z zero-z fibers x x in
    let H := first (unit-normalized-loop-action-data funext extext A seg-A z zero-z fibers x) in
    let comp-path := ap-hom-pullback-cone-composition A A seg-A seg-A O x x x id id in
    let u := id-comp-is-segal A seg-A x x id in
    let ut := id-comp-is-segal A seg-A t t id-t in
    let d := concat C (eval comp-t) (eval (f comp)) (step comp)
      (ap W C comp-t (f comp) eval comp-path) (H (x , comp)) in
    let post-unit := pointed-postcomposition-action-at-identity extext A seg-A z zero-z t x raw in
    let original-unit := ap V C comp id step u in
    let dest := concat C (eval comp-t) (eval id-t) raw
      (ap W C comp-t id-t eval ut)
      (represented-loop-at-identity-is-chosen-null extext A seg-A z zero-z t x raw) in
    (eval comp-t , (step comp , (step id , (raw , (d , (original-unit , (post-unit , dest)))))))

#def explicit-chosen-composite-unit-loop-computation
  uses (funext extext A seg-A z zero-z fibers x)
  : let O := looped-object-of-recovery extext A seg-A z zero-z fibers in
    let b := zero-morphism A seg-A z zero-z (O x) x in
    let (a0 , (a1 , (a2 , (raw , (direct , (u , (v , expected))))))) :=
      explicit-chosen-composite-unit-loop-data in
    concat (b = b) a0 a2 raw (concat (b = b) a0 a1 a2 direct u) v = expected
  :=
    let O := looped-object-of-recovery extext A seg-A z zero-z fibers in
    let t := O x in
    let V := hom A x x in
    let W := hom A t t in
    let b := zero-morphism A seg-A z zero-z t x in
    let C := b = b in
    let raw := first (second (chosen-loop-square-from-fibers extext A seg-A z zero-z fibers x)) in
    let id := id-hom A x in
    let id-t := id-hom A t in
    let f := ap-hom A A O x x in
    let comp := comp-is-segal A seg-A x x x id id in
    let comp-t := comp-is-segal A seg-A t t t id-t id-t in
    let eval := first (equiv-hom-to-chosen-loop-path-at-test extext A seg-A z zero-z fibers t x) in
    let step := marked-action-of-original-arrow-at-loop-apex extext A seg-A z zero-z fibers x x in
    let H-data := unit-normalized-loop-action-data funext extext A seg-A z zero-z fibers x in
    let H := \ (e : V) → first H-data (x , e) in
    let comp-path := ap-hom-pullback-cone-composition A A seg-A seg-A O x x x id id in
    let u := id-comp-is-segal A seg-A x x id in
    let ut := id-comp-is-segal A seg-A t t id-t in
    let ut' := concat W comp-t (f comp) id-t comp-path (ap V W comp id f u) in
    let h := represented-loop-at-identity-is-chosen-null extext A seg-A z zero-z t x raw in
    let post-unit := pointed-postcomposition-action-at-identity extext A seg-A z zero-z t x raw in
    let original-unit := ap V C comp id step u in
    let before := eval comp-t in
    let at-id := eval id-t in
    let after := step id in
    let apUt := ap W C comp-t id-t eval ut in
    let normalize := \ (e : comp-t = id-t) →
      concat C before at-id after (ap W C comp-t id-t eval e) (H id) in
    let (_ , (_ , (_ , (_ , (d , _))))) := explicit-chosen-composite-unit-loop-data in
    let add-post := \ (e : before = after) → concat C before after raw e post-unit in
    let first-step := followed-image-comparison-along-path V W C f eval step H comp-t comp id comp-path u in
    let second-step := ap (comp-t = id-t) (before = after) ut' ut normalize
      (ap-hom-composition-comparison-at-left-unit A A seg-A seg-A O x x id) in
    let canonical := explicit-loop-action-unit extext A seg-A z zero-z fibers x in
    let third-step := ap (at-id = after) (before = raw) (H id) canonical
      (\ e → add-post (concat C before at-id after apUt e)) (second H-data) in
    let cancel := section-postconcat C at-id after raw post-unit h in
    let source := add-post (concat C before (step comp) after d original-unit) in
    let dest := concat C before at-id raw apUt h in
    quintuple-concat (before = raw) source (add-post (normalize ut')) (add-post (normalize ut))
      (add-post (concat C before at-id after apUt canonical))
      (concat C before at-id raw apUt (concat C at-id after raw canonical post-unit)) dest
      (ap (before = after) (before = raw) (concat C before (step comp) after d original-unit)
        (normalize ut') add-post first-step)
      (ap (before = after) (before = raw) (normalize ut') (normalize ut) add-post second-step)
      third-step
      (associative-concat C before at-id after raw apUt canonical post-unit)
      (ap (at-id = raw) (before = raw) (concat C at-id after raw canonical post-unit) h
        (concat C before at-id raw apUt) cancel)

#end normalized-direct-loop-unit
```
