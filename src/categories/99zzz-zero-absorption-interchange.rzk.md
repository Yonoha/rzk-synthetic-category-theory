# Interchange of zero absorption under whiskering

The two absorptions of a zero morphism between an incoming and an
outgoing arrow give the same path after inserting the actual Segal
associator. The proof computes both routes using the chosen terminal
and initial contractions, then applies the four-arrow pentagon.
See Cnossen, Definitions 4.1.1 and 4.1.6 and Lemma 4.1.7.

```rzk
#lang rzk-1

#def rotate-pentagon-across-first-and-last-edge
  ( W : U)
  ( x l r j m : W)
  ( p : x = l)
  ( q : l = r)
  ( v : r = j)
  ( a : x = m)
  ( b : m = j)
  ( pentagon : concat W x m j a b = triple-concat W x l r j p q v)
  : concat W l x m (rev W x l p) a =
      triple-concat W l r j m q v (rev W m j b)
  :=
    let short := concat W x m j a b in
    let long := triple-concat W x l r j p q v in
    let b-back := rev W m j b in
    let right := triple-concat W l r j m q v b-back in
    let middle := concat W l r j q v in
    let group := concat W l j m middle b-back in
    let lifted := quadruple-concat (x = m) a (concat W x j m short b-back)
      (concat W x j m long b-back) (concat W x l m p group) (concat W x l m p right)
      (rev (x = m) (concat W x j m short b-back) a (retraction-postconcat W x m j b a))
      (concat-eq-left W x j m short long pentagon b-back)
      (associative-concat W x l j m p middle b-back)
      (concat-eq-right W x l m p group right (associative-concat W l r j m q v b-back)) in
    concat (l = m) (concat W l x m (rev W x l p) a)
      (concat W l x m (rev W x l p) (concat W x l m p right)) right
      (concat-eq-right W l x m (rev W x l p) a (concat W x l m p right) lifted)
      (retraction-preconcat W x l m p right)

#section normalize-postcomposition-factorization

#variable A : U
#variable seg-A : is-segal A
#variable z : A
#variable zero-z : is-zero-object A z

#def zero-factorization-at-canonical-terminal-leg uses (A seg-A z zero-z)
  ( s y : A)
  ( v : hom A z y)
  : let terminal := second zero-z s in
    let initial := first zero-z y in
    let pre := comp-is-segal A seg-A s z y (first terminal) in
    zero-morphism-factorization A seg-A z zero-z s y (first terminal) v =
      ap (hom A z y) (hom A s y) v (first initial) pre
        (all-elements-equal-is-contr (hom A z y) initial v (first initial))
  :=
    let terminal := second zero-z s in
    let initial := first zero-z y in
    let into-zero := first terminal in
    let out := first initial in
    let D := hom A s z in
    let V := hom A z y in
    let W := hom A s y in
    let post := postcomp-is-segal A seg-A z y v s in
    let pre := comp-is-segal A seg-A s z y into-zero in
    let self := all-elements-equal-is-contr D terminal into-zero into-zero in
    let q := ap V W v out pre (all-elements-equal-is-contr V initial v out) in
    let start := pre v in
    let base := pre out in
    concat (start = base) (zero-morphism-factorization A seg-A z zero-z s y into-zero v)
      (concat W start start base refl q) q
      (ap (into-zero = into-zero) (start = base) self refl
        (\ p → concat W start start base (ap D W into-zero into-zero post p) q)
        (all-paths-equal-is-contr D terminal into-zero into-zero self refl))
      (left-unit-concat W start base q)

#end normalize-postcomposition-factorization

#section fourfold-absorption-contractions

#variable extext : ExtExt
#variable A : U
#variable seg-A : is-segal A
#variables s t z y w : A
#variable k : hom A s t
#variable g : hom A t z
#variable v : hom A z y
#variable f : hom A y w

#def whiskered-pre-then-post-absorption uses (extext A seg-A s t z y w k g v f)
  ( u : hom A s z)
  ( d : hom A z w)
  ( p : comp-is-segal A seg-A s t z k g = u)
  ( q : comp-is-segal A seg-A z y w v f = d)
  : (comp-is-segal A seg-A s y w (comp-is-segal A seg-A s t y k (comp-is-segal A seg-A t z y g v)) f) =
    comp-is-segal A seg-A s z w u d
  :=
    let D := hom A s z in
    let E := hom A z w in
    let C := hom A s y in
    let W := hom A s w in
    let kg := comp-is-segal A seg-A s t z k g in
    let gv := comp-is-segal A seg-A t z y g v in
    let vf := comp-is-segal A seg-A z y w v f in
    let post-v := postcomp-is-segal A seg-A z y v s in
    let post-f := postcomp-is-segal A seg-A y w f s in
    let pre-u := comp-is-segal A seg-A s z w u in
    let start := post-f (comp-is-segal A seg-A s t y k gv) in
    let left := post-f (post-v kg) in
    let after-terminal := post-f (post-v u) in
    let after-assoc := pre-u vf in
    quadruple-concat W start left after-terminal after-assoc (pre-u d)
      (ap C W (comp-is-segal A seg-A s t y k gv) (post-v kg) post-f
        (rev-associative-is-segal extext A seg-A s t z y k g v))
      (ap C W (post-v kg) (post-v u) post-f (ap D C kg u post-v p))
      (associative-is-segal extext A seg-A s z y w u v f)
      (ap E W vf d pre-u q)

#def whiskered-post-then-pre-absorption uses (extext A seg-A s t z y w k g v f)
  ( u : hom A s z)
  ( d : hom A z w)
  ( p : comp-is-segal A seg-A s t z k g = u)
  ( q : comp-is-segal A seg-A z y w v f = d)
  : (comp-is-segal A seg-A s y w (comp-is-segal A seg-A s t y k (comp-is-segal A seg-A t z y g v)) f) =
    comp-is-segal A seg-A s z w u d
  :=
    let D := hom A s z in
    let E := hom A z w in
    let B := hom A t w in
    let W := hom A s w in
    let kg := comp-is-segal A seg-A s t z k g in
    let gv := comp-is-segal A seg-A t z y g v in
    let vf := comp-is-segal A seg-A z y w v f in
    let pre-k := comp-is-segal A seg-A s t w k in
    let pre-g := comp-is-segal A seg-A t z w g in
    let post-d := postcomp-is-segal A seg-A z w d s in
    let start := comp-is-segal A seg-A s y w (comp-is-segal A seg-A s t y k gv) f in
    let right := pre-k (comp-is-segal A seg-A t y w gv f) in
    let after-assoc := pre-k (pre-g vf) in
    let after-initial := pre-k (pre-g d) in
    quintuple-concat W start right after-assoc after-initial (post-d kg) (post-d u)
      (associative-is-segal extext A seg-A s t y w k gv f)
      (ap B W (comp-is-segal A seg-A t y w gv f) (pre-g vf) pre-k
        (associative-is-segal extext A seg-A t z y w g v f))
      (ap B W (pre-g vf) (pre-g d) pre-k (ap E B vf d pre-g q))
      (rev-associative-is-segal extext A seg-A s t z w k g d)
      (ap D W kg u post-d p)

#def compare-whiskered-absorption-routes uses (extext A seg-A s t z y w k g v f)
  ( u : hom A s z)
  ( d : hom A z w)
  ( p : comp-is-segal A seg-A s t z k g = u)
  ( q : comp-is-segal A seg-A z y w v f = d)
  : whiskered-pre-then-post-absorption u d p q = whiskered-post-then-pre-absorption u d p q
  :=
    let D := hom A s z in
    let E := hom A z w in
    let C := hom A s y in
    let B := hom A t w in
    let W := hom A s w in
    let kg := comp-is-segal A seg-A s t z k g in
    let gv := comp-is-segal A seg-A t z y g v in
    let vf := comp-is-segal A seg-A z y w v f in
    let post-v := postcomp-is-segal A seg-A z y v s in
    let post-f := postcomp-is-segal A seg-A y w f s in
    let pre-k := comp-is-segal A seg-A s t w k in
    let pre-g := comp-is-segal A seg-A t z w g in
    let middle := comp-is-segal A seg-A s t y k gv in
    let left := post-f (post-v kg) in
    let start := post-f middle in
    let right := pre-k (comp-is-segal A seg-A t y w gv f) in
    let far-right := pre-k (pre-g vf) in
    let paired := comp-is-segal A seg-A s z w kg vf in
    let left-seg := associative-is-segal extext A seg-A s t z y k g v in
    let left-step := ap C W (post-v kg) middle post-f left-seg in
    let left-back := ap C W middle (post-v kg) post-f (rev C (post-v kg) middle left-seg) in
    let right-step := associative-is-segal extext A seg-A s t y w k gv f in
    let right-assoc := ap B W (comp-is-segal A seg-A t y w gv f) (pre-g vf) pre-k
      (associative-is-segal extext A seg-A t z y w g v f) in
    let paired-step := associative-is-segal extext A seg-A s z y w kg v f in
    let paired-to-right := associative-is-segal extext A seg-A s t z w k g vf in
    let paired-back := rev W paired far-right paired-to-right in
    let reduced-left := concat W start left paired (rev W left start left-step) paired-step in
    let reduced-right := triple-concat W start right far-right paired right-step right-assoc paired-back in
    let left-computation := concat (start = paired) (whiskered-pre-then-post-absorption kg vf refl refl)
      (concat W start left paired left-back paired-step) reduced-left
      (concat-eq-right W start left paired left-back (concat W left left paired refl paired-step) paired-step
        (left-unit-concat W left paired paired-step))
      (concat-eq-left W start left paired left-back (rev W left start left-step)
        (ap-rev C W (post-v kg) middle post-f left-seg) paired-step) in
    let restore-right := concat-eq-right W start right paired right-step
      (concat W right far-right paired right-assoc paired-back)
      (concat W right far-right paired right-assoc (concat W far-right far-right paired refl paired-back))
      (concat-eq-right W right far-right paired right-assoc paired-back
        (concat W far-right far-right paired refl paired-back)
        (rev (far-right = paired) (concat W far-right far-right paired refl paired-back) paired-back
          (left-unit-concat W far-right paired paired-back))) in
    let base := triple-concat (start = paired) (whiskered-pre-then-post-absorption kg vf refl refl)
      reduced-left reduced-right (whiskered-post-then-pre-absorption kg vf refl refl)
      left-computation
      (rotate-pentagon-across-first-and-last-edge W left start right far-right paired
        left-step right-step right-assoc paired-step paired-to-right
        (segal-associator-pentagon extext A seg-A s t z y w k g v f))
      restore-right in
    ind-path D kg
      (\ u' p' →
        (d' : E) → (q' : vf = d') →
        whiskered-pre-then-post-absorption u' d' p' q' = whiskered-post-then-pre-absorption u' d' p' q')
      (\ d' q' → ind-path E vf
        (\ d'' q'' → whiskered-pre-then-post-absorption kg d'' refl q'' =
          whiskered-post-then-pre-absorption kg d'' refl q'')
        base d' q') u p d q

#end fourfold-absorption-contractions

#section actual-zero-absorption-interchange

#variable extext : ExtExt
#variable A : U
#variable seg-A : is-segal A
#variable z : A
#variable zero-z : is-zero-object A z

#def zero-absorption-interchange uses (extext A seg-A z zero-z)
  ( s t y w : A)
  ( k : hom A s t)
  ( f : hom A y w)
  : let C := hom A s y in
    let B := hom A t w in
    let W := hom A s w in
    let post-f := postcomp-is-segal A seg-A y w f s in
    let post-f-t := postcomp-is-segal A seg-A y w f t in
    let pre-k := comp-is-segal A seg-A s t w k in
    let zero-ty := zero-morphism A seg-A z zero-z t y in
    let zero-sy := zero-morphism A seg-A z zero-z s y in
    let zero-tw := zero-morphism A seg-A z zero-z t w in
    let zero-sw := zero-morphism A seg-A z zero-z s w in
    let k-zero := comp-is-segal A seg-A s t y k zero-ty in
    let start := post-f k-zero in
    concat W start (post-f zero-sy) zero-sw
      (ap C W k-zero zero-sy post-f (precompose-zero-morphism extext A seg-A z zero-z s t y k))
      (postcompose-zero-morphism extext A seg-A z zero-z s y w f) =
    triple-concat W start (pre-k (post-f-t zero-ty)) (pre-k zero-tw) zero-sw
      (associative-is-segal extext A seg-A s t y w k zero-ty f)
      (ap B W (post-f-t zero-ty) zero-tw pre-k
        (postcompose-zero-morphism extext A seg-A z zero-z t y w f))
      (precompose-zero-morphism extext A seg-A z zero-z s t w k)
  :=
    let C := hom A s y in
    let B := hom A t w in
    let D := hom A s z in
    let E := hom A z w in
    let W := hom A s w in
    let terminal-s := second zero-z s in
    let initial-w := first zero-z w in
    let g := first (second zero-z t) in
    let u := first terminal-s in
    let v := first (first zero-z y) in
    let d := first initial-w in
    let kg := comp-is-segal A seg-A s t z k g in
    let vf := comp-is-segal A seg-A z y w v f in
    let p := all-elements-equal-is-contr D terminal-s kg u in
    let q := all-elements-equal-is-contr E initial-w vf d in
    let post-f := postcomp-is-segal A seg-A y w f s in
    let post-f-t := postcomp-is-segal A seg-A y w f t in
    let post-v := postcomp-is-segal A seg-A z y v s in
    let post-d := postcomp-is-segal A seg-A z w d s in
    let pre-k := comp-is-segal A seg-A s t w k in
    let pre-g := comp-is-segal A seg-A t z w g in
    let pre-u := comp-is-segal A seg-A s z w u in
    let zero-ty := zero-morphism A seg-A z zero-z t y in
    let zero-sy := zero-morphism A seg-A z zero-z s y in
    let zero-tw := zero-morphism A seg-A z zero-z t w in
    let zero-sw := zero-morphism A seg-A z zero-z s w in
    let k-zero := comp-is-segal A seg-A s t y k zero-ty in
    let start := post-f k-zero in
    let left := post-f (post-v kg) in
    let left-canonical := post-f zero-sy in
    let left-paired := pre-u vf in
    let right := pre-k (post-f-t zero-ty) in
    let right-paired := pre-k (pre-g vf) in
    let right-canonical := pre-k zero-tw in
    let right-contracted := post-d kg in
    let ap-p-v := ap D C kg u post-v p in
    let ap-p-d := ap D W kg u post-d p in
    let ap-q-u := ap E W vf d pre-u q in
    let ap-q-g := ap E B vf d pre-g q in
    let left-pre := precompose-zero-morphism extext A seg-A z zero-z s t y k in
    let left-post := postcompose-zero-morphism extext A seg-A z zero-z s y w f in
    let left-pre-image := ap C W k-zero zero-sy post-f left-pre in
    let pre-assoc := rev-associative-is-segal extext A seg-A s t z y k g v in
    let left-pre-factor := zero-morphism-factorization A seg-A z zero-z s y kg v in
    let left-one := ap C W k-zero (post-v kg) post-f pre-assoc in
    let left-two := ap C W (post-v kg) zero-sy post-f ap-p-v in
    let left-three := associative-is-segal extext A seg-A s z y w u v f in
    let left-four := zero-morphism-factorization A seg-A z zero-z s w u vf in
    let left-pre-split := concat W start left left-canonical
      left-one (ap C W (post-v kg) zero-sy post-f left-pre-factor) in
    let left-pre-normal := concat W start left left-canonical left-one left-two in
    let left-pre-compare := concat (start = left-canonical)
      left-pre-image left-pre-split left-pre-normal
      (ap-concat C W k-zero (post-v kg) zero-sy post-f pre-assoc left-pre-factor)
      (concat-eq-right W start left left-canonical left-one
        (ap C W (post-v kg) zero-sy post-f left-pre-factor) left-two
        (ap ((post-v kg) = zero-sy) (left = left-canonical) left-pre-factor ap-p-v
          (ap C W (post-v kg) zero-sy post-f) (zero-factorization-at-canonical-initial-leg A seg-A z zero-z s y kg))) in
    let left-post-normal := concat W left-canonical left-paired zero-sw left-three ap-q-u in
    let left-post-compare := concat-eq-right W left-canonical left-paired zero-sw left-three left-four ap-q-u
      (zero-factorization-at-canonical-terminal-leg A seg-A z zero-z s w vf) in
    let left-actual := concat W start left-canonical zero-sw left-pre-image left-post in
    let left-normal := whiskered-pre-then-post-absorption extext A seg-A s t z y w k g v f u d p q in
    let left-compare := triple-concat (start = zero-sw) left-actual
      (concat W start left-canonical zero-sw left-pre-normal left-post)
      (concat W start left-canonical zero-sw left-pre-normal left-post-normal) left-normal
      (concat-eq-left W start left-canonical zero-sw left-pre-image left-pre-normal left-pre-compare left-post)
      (concat-eq-right W start left-canonical zero-sw left-pre-normal left-post left-post-normal left-post-compare)
      (associative-concat W start left left-canonical zero-sw left-one left-two left-post-normal) in
    let right-pre := precompose-zero-morphism extext A seg-A z zero-z s t w k in
    let right-post := postcompose-zero-morphism extext A seg-A z zero-z t y w f in
    let right-post-image := ap B W (post-f-t zero-ty) zero-tw pre-k right-post in
    let post-assoc := associative-is-segal extext A seg-A t z y w g v f in
    let right-post-factor := zero-morphism-factorization A seg-A z zero-z t w g vf in
    let right-one := associative-is-segal extext A seg-A s t y w k zero-ty f in
    let right-two := ap B W (post-f-t zero-ty) (pre-g vf) pre-k post-assoc in
    let right-three := ap B W (pre-g vf) zero-tw pre-k ap-q-g in
    let right-four := rev-associative-is-segal extext A seg-A s t z w k g d in
    let right-five := zero-morphism-factorization A seg-A z zero-z s w kg d in
    let right-post-split := concat W right right-paired right-canonical
      right-two (ap B W (pre-g vf) zero-tw pre-k right-post-factor) in
    let right-post-normal := concat W right right-paired right-canonical right-two right-three in
    let right-post-compare := concat (right = right-canonical) right-post-image right-post-split right-post-normal
      (ap-concat B W (post-f-t zero-ty) (pre-g vf) zero-tw pre-k post-assoc right-post-factor)
      (concat-eq-right W right right-paired right-canonical right-two
        (ap B W (pre-g vf) zero-tw pre-k right-post-factor) right-three
        (ap ((pre-g vf) = zero-tw) (right-paired = right-canonical) right-post-factor ap-q-g
          (ap B W (pre-g vf) zero-tw pre-k) (zero-factorization-at-canonical-terminal-leg A seg-A z zero-z t w vf))) in
    let right-pre-normal := concat W right-canonical right-contracted zero-sw right-four ap-p-d in
    let right-pre-compare := concat-eq-right W right-canonical right-contracted zero-sw right-four right-five ap-p-d
      (zero-factorization-at-canonical-initial-leg A seg-A z zero-z s w kg) in
    let right-actual := triple-concat W start right right-canonical zero-sw right-one right-post-image right-pre in
    let right-normal := whiskered-post-then-pre-absorption extext A seg-A s t z y w k g v f u d p q in
    let intermediate := concat W right right-canonical zero-sw right-post-normal right-pre in
    let normalized-tail := concat W right right-canonical zero-sw right-post-normal right-pre-normal in
    let reassociated-tail := triple-concat W right right-paired right-canonical zero-sw right-two right-three right-pre-normal in
    let tail-compare := triple-concat (right = zero-sw)
      (concat W right right-canonical zero-sw right-post-image right-pre) intermediate normalized-tail reassociated-tail
      (concat-eq-left W right right-canonical zero-sw right-post-image right-post-normal right-post-compare right-pre)
      (concat-eq-right W right right-canonical zero-sw right-post-normal right-pre right-pre-normal right-pre-compare)
      (associative-concat W right right-paired right-canonical zero-sw right-two right-three right-pre-normal) in
    let right-compare := concat-eq-right W start right zero-sw right-one
      (concat W right right-canonical zero-sw right-post-image right-pre)
      reassociated-tail tail-compare in
    triple-concat (start = zero-sw) left-actual left-normal right-normal right-actual
      left-compare
      (compare-whiskered-absorption-routes extext A seg-A s t z y w k g v f u d p q)
      (rev (start = zero-sw) right-actual right-normal right-compare)

#end actual-zero-absorption-interchange
```
