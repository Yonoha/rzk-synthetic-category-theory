# Precomposition of represented loop paths

Precomposing an arrow into a supplied loop object precomposes the
represented loop path, with the basepoint change given by standard
precomposition absorption. The calculation uses the actual Segal
associator and coherence of absorption for two successive arrows.
See Cnossen, Definition 4.1.6, Lemma 4.1.7 and Theorem 4.2.2.

```rzk
#lang rzk-1

#def ap-conjugate-loop-along-path
  ( V W : U)
  ( f : V → W)
  ( x y : V)
  ( p : x = y)
  ( l : y = y)
  : ap V W x x f (conjugate-loop-along-path V x y p l) =
      conjugate-loop-along-path W (f x) (f y) (ap V W x y f p) (ap V W y y f l)
  :=
    ind-path V x
      (\ y' p' → (l' : y' = y') →
        ap V W x x f (conjugate-loop-along-path V x y' p' l') =
          conjugate-loop-along-path W (f x) (f y') (ap V W x y' f p') (ap V W y' y' f l'))
      (\ l' →
        let image := ap V W x x f l' in
        let inner := conjugate-loop-along-path V x x refl l' in
        let outer := conjugate-loop-along-path W (f x) (f x) refl image in
        concat (f x = f x) (ap V W x x f inner) image outer
          (ap (x = x) (f x = f x) inner l' (ap V W x x f) (left-unit-concat V x x l'))
          (rev (f x = f x) outer image (left-unit-concat W (f x) (f x) image)))
      y p l

#section represented-loop-path-precomposition

#variable extext : ExtExt
#variable A : U
#variable seg-A : is-segal A
#variable z : A
#variable zero-z : is-zero-object A z

#def represented-path-in-loop-square-precomposition uses (extext A seg-A z zero-z)
  ( s t oy y : A)
  ( null : zero-morphism A seg-A z zero-z oy y = zero-morphism A seg-A z zero-z oy y)
  ( k : hom A s t)
  ( h : hom A t oy)
  : let V := hom A t y in
    let W := hom A s y in
    let pre := comp-is-segal A seg-A s t y k in
    let base-s := zero-morphism A seg-A z zero-z s y in
    let base-t := zero-morphism A seg-A z zero-z t y in
    let kh := comp-is-segal A seg-A s t oy k h in
    let absorb-k := precompose-zero-morphism extext A seg-A z zero-z s t y k in
    represented-path-in-loop-square extext A seg-A z zero-z s y oy null kh =
      conjugate-loop-along-path W base-s (pre base-t) (rev W (pre base-t) base-s absorb-k)
        (ap V W base-t base-t pre
          (represented-path-in-loop-square extext A seg-A z zero-z t y oy null h))
  :=
    let UY := hom A oy y in
    let V := hom A t y in
    let W := hom A s y in
    let pre := comp-is-segal A seg-A s t y k in
    let pre-h := comp-is-segal A seg-A t oy y h in
    let kh := comp-is-segal A seg-A s t oy k h in
    let pre-kh := comp-is-segal A seg-A s oy y kh in
    let base-s := zero-morphism A seg-A z zero-z s y in
    let base-t := zero-morphism A seg-A z zero-z t y in
    let base-oy := zero-morphism A seg-A z zero-z oy y in
    let mid-t := pre base-t in
    let h-zero := pre-h base-oy in
    let mid-h := pre h-zero in
    let kh-zero := pre-kh base-oy in
    let absorb-k := precompose-zero-morphism extext A seg-A z zero-z s t y k in
    let absorb-h := precompose-zero-morphism extext A seg-A z zero-z t oy y h in
    let absorb-kh := precompose-zero-morphism extext A seg-A z zero-z s oy y kh in
    let b-k := rev W mid-t base-s absorb-k in
    let b-h := rev V h-zero base-t absorb-h in
    let b-kh := rev W kh-zero base-s absorb-kh in
    let pre-b-h := ap V W base-t h-zero pre b-h in
    let pre-absorb-h := ap V W h-zero base-t pre absorb-h in
    let assoc := associative-is-segal extext A seg-A s t oy y k h base-oy in
    let assoc-back := rev W kh-zero mid-h assoc in
    let l-h := ap UY V base-oy base-oy pre-h null in
    let l-kh := ap UY W base-oy base-oy pre-kh null in
    let l-nested := ap UY W base-oy base-oy (\ v → pre (pre-h v)) null in
    let pre-l-h := ap V W h-zero h-zero pre l-h in
    let comp-absorb := triple-concat W kh-zero mid-h mid-t base-s assoc pre-absorb-h absorb-k in
    let pre-absorb-h-back := rev W mid-h mid-t pre-absorb-h in
    let tail := concat W mid-h mid-t base-s pre-absorb-h absorb-k in
    let base-comparison := quadruple-concat (base-s = kh-zero) b-kh
      (rev W kh-zero base-s comp-absorb)
      (concat W base-s mid-h kh-zero (rev W mid-h base-s tail) assoc-back)
      (concat W base-s mid-h kh-zero (concat W base-s mid-t mid-h b-k pre-absorb-h-back) assoc-back)
      (concat W base-s mid-h kh-zero (concat W base-s mid-t mid-h b-k pre-b-h) assoc-back)
      (ap (kh-zero = base-s) (base-s = kh-zero) absorb-kh comp-absorb (rev W kh-zero base-s)
        (precompose-zero-morphism-composite extext A seg-A z zero-z s t oy y k h))
      (rev-concat W kh-zero mid-h base-s assoc tail)
      (concat-eq-left W base-s mid-h kh-zero (rev W mid-h base-s tail)
        (concat W base-s mid-t mid-h b-k pre-absorb-h-back)
        (rev-concat W mid-h mid-t base-s pre-absorb-h absorb-k) assoc-back)
      (concat-eq-left W base-s mid-h kh-zero
        (concat W base-s mid-t mid-h b-k pre-absorb-h-back)
        (concat W base-s mid-t mid-h b-k pre-b-h)
        (concat-eq-right W base-s mid-t mid-h b-k pre-absorb-h-back pre-b-h
          (rev (mid-t = mid-h) pre-b-h pre-absorb-h-back
            (ap-rev V W h-zero base-t pre absorb-h))) assoc-back) in
    let l-nested-to-kh := conjugate-loop-commuting-path W mid-h kh-zero assoc-back l-nested l-kh
      (nat-htpy UY W (\ v → pre (pre-h v)) pre-kh
        (\ v → rev W (pre-kh v) (pre (pre-h v))
          (associative-is-segal extext A seg-A s t oy y k h v)) base-oy base-oy null) in
    let represented-kh := represented-path-in-loop-square extext A seg-A z zero-z s y oy null kh in
    let represented-h := represented-path-in-loop-square extext A seg-A z zero-z t y oy null h in
    let start-normal := conjugate-loop-along-path W base-s kh-zero b-kh l-kh in
    let pasted := concat W base-s mid-t mid-h b-k pre-b-h in
    let full := concat W base-s mid-h kh-zero pasted assoc-back in
    let from-pasted := conjugate-loop-along-path W base-s kh-zero full l-kh in
    let conjugate-pasted := conjugate-loop-along-path W base-s mid-h pasted in
    let assoc-conjugate := conjugate-loop-along-path W mid-h kh-zero assoc-back l-kh in
    let conj-k := conjugate-loop-along-path W base-s mid-t b-k in
    let conj-h := conjugate-loop-along-path V base-t h-zero b-h l-h in
    let conj-h-image := conjugate-loop-along-path W mid-t mid-h pre-b-h pre-l-h in
    let path-to-nested := concat (mid-h = mid-h) assoc-conjugate l-nested pre-l-h
      (rev (mid-h = mid-h) l-nested assoc-conjugate l-nested-to-kh)
      (ap-comp UY V W base-oy base-oy pre-h pre null) in
    let shape-comparison := quadruple-concat (base-s = base-s) from-pasted
      (conjugate-pasted assoc-conjugate) (conjugate-pasted pre-l-h)
      (conj-k conj-h-image) (conj-k (ap V W base-t base-t pre conj-h))
      (rev (base-s = base-s) (conjugate-pasted assoc-conjugate) from-pasted
        (conjugate-loop-along-concatenation W base-s mid-h kh-zero pasted assoc-back l-kh))
      (ap (mid-h = mid-h) (base-s = base-s) assoc-conjugate pre-l-h conjugate-pasted path-to-nested)
      (rev (base-s = base-s) (conj-k conj-h-image) (conjugate-pasted pre-l-h)
        (conjugate-loop-along-concatenation W base-s mid-t mid-h b-k pre-b-h pre-l-h))
      (ap (mid-t = mid-t) (base-s = base-s) conj-h-image (ap V W base-t base-t pre conj-h) conj-k
        (rev (mid-t = mid-t) (ap V W base-t base-t pre conj-h) conj-h-image
          (ap-conjugate-loop-along-path V W pre base-t h-zero b-h l-h))) in
    quadruple-concat (base-s = base-s) represented-kh start-normal from-pasted
      (conj-k (ap V W base-t base-t pre conj-h)) (conj-k (ap V W base-t base-t pre represented-h))
      (represented-path-in-loop-square-via-precomposition-absorption extext A seg-A z zero-z s y oy null kh)
      (ap (base-s = kh-zero) (base-s = base-s) b-kh full
        (\ p → conjugate-loop-along-path W base-s kh-zero p l-kh) base-comparison)
      shape-comparison
      (ap (base-t = base-t) (base-s = base-s) conj-h represented-h
        (\ l → conj-k (ap V W base-t base-t pre l))
        (rev (base-t = base-t) represented-h conj-h
          (represented-path-in-loop-square-via-precomposition-absorption extext A seg-A z zero-z t y oy null h)))

#end represented-loop-path-precomposition
```
