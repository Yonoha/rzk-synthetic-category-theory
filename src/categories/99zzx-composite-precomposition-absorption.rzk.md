# Precomposition absorption for a composite

The actual absorption for a composite is the Segal associator followed
by the two successive absorptions. The calculation uses the pentagon and
the contraction of the hom type into the chosen zero object. This is a
basepoint coherence for Cnossen, Definitions 4.1.1 and 4.1.6,
Lemma 4.1.7 and Theorem 4.2.2.

```rzk
#lang rzk-1

#section composite-precomposition-absorption

#variable extext : ExtExt
#variable A : U
#variable seg-A : is-segal A
#variable z : A
#variable zero-z : is-zero-object A z

#def zero-factorization-at-canonical-initial-leg uses (A seg-A z zero-z)
  ( t y : A)
  ( u : hom A t z)
  : let initial := first zero-z y in
    let terminal := second zero-z t in
    let out := first initial in
    let post := postcomp-is-segal A seg-A z y out t in
    zero-morphism-factorization A seg-A z zero-z t y u out =
      ap (hom A t z) (hom A t y) u (first terminal) post
        (all-elements-equal-is-contr (hom A t z) terminal u (first terminal))
  :=
    let initial := first zero-z y in
    let terminal := second zero-z t in
    let out := first initial in
    let into-zero := first terminal in
    let post := postcomp-is-segal A seg-A z y out t in
    let pre := comp-is-segal A seg-A t z y into-zero in
    let contraction := ap (hom A t z) (hom A t y) u into-zero post
      (all-elements-equal-is-contr (hom A t z) terminal u into-zero) in
    let self := all-elements-equal-is-contr (hom A z y) initial out out in
    ap (out = out) (post u = post into-zero) self refl
      (\ r → concat (hom A t y) (post u) (post into-zero) (post into-zero) contraction
        (ap (hom A z y) (hom A t y) out out pre r))
      (all-paths-equal-is-contr (hom A z y) initial out out self refl)

#def whisker-zero-factorization-at-canonical-initial-leg uses (extext A seg-A z zero-z)
  ( s t y : A)
  ( k : hom A s t)
  ( u : hom A t z)
  : let out := first (first zero-z y) in
    let post-t := postcomp-is-segal A seg-A z y out t in
    let pre-y := comp-is-segal A seg-A s t y k in
    let ku := comp-is-segal A seg-A s t z k u in
    let W := hom A s y in
    let base-t := zero-morphism A seg-A z zero-z t y in
    let base-s := zero-morphism A seg-A z zero-z s y in
    let start := comp-is-segal A seg-A s z y ku out in
    zero-morphism-factorization A seg-A z zero-z s y ku out =
      triple-concat W start (pre-y (post-t u)) (pre-y base-t) base-s
        (associative-is-segal extext A seg-A s t z y k u out)
        (ap (hom A t y) W (post-t u) base-t pre-y
          (zero-morphism-factorization A seg-A z zero-z t y u out))
        (precompose-zero-morphism extext A seg-A z zero-z s t y k)
  :=
    let out := first (first zero-z y) in
    let terminal-s := second zero-z s in
    let terminal-t := second zero-z t in
    let into-s := first terminal-s in
    let into-t := first terminal-t in
    let Ds := hom A s z in
    let Dt := hom A t z in
    let V := hom A t y in
    let W := hom A s y in
    let pre-z := comp-is-segal A seg-A s t z k in
    let pre-y := comp-is-segal A seg-A s t y k in
    let post-s := postcomp-is-segal A seg-A z y out s in
    let post-t := postcomp-is-segal A seg-A z y out t in
    let base-s := post-s into-s in
    let base-t := post-t into-t in
    let ku := pre-z u in
    let k-into := pre-z into-t in
    let start := post-s ku in
    let middle-left := post-s k-into in
    let middle-right := pre-y base-t in
    let after-assoc := pre-y (post-t u) in
    let factor-s := zero-morphism-factorization A seg-A z zero-z s y ku out in
    let factor-t := zero-morphism-factorization A seg-A z zero-z t y u out in
    let factor-k := zero-morphism-factorization A seg-A z zero-z s y k-into out in
    let absorb-k := precompose-zero-morphism extext A seg-A z zero-z s t y k in
    let c := all-elements-equal-is-contr Dt terminal-t u into-t in
    let image := ap Dt Ds u into-t pre-z c in
    let d := all-elements-equal-is-contr Ds terminal-s k-into into-s in
    let e := all-elements-equal-is-contr Ds terminal-s ku into-s in
    let path-to-middle := ap Ds W ku k-into post-s image in
    let path-to-base := ap Ds W k-into into-s post-s d in
    let assoc := \ (v : Dt) → associative-is-segal extext A seg-A s t z y k v out in
    let a := assoc u in
    let a-center := assoc into-t in
    let pre-factor-t := ap V W (post-t u) base-t pre-y factor-t in
    let c-image := ap Dt V u into-t post-t c in
    let recovery-k := concat W middle-left middle-right base-s a-center absorb-k in
    let pre-c-image := ap V W (post-t u) base-t pre-y c-image in
    let normalized := ap Ds W ku into-s post-s e in
    let pasted-path := concat Ds ku k-into into-s image d in
    let first-leg := concat W start middle-left base-s path-to-middle factor-k in
    let first-leg-normalized := concat W start middle-left base-s path-to-middle path-to-base in
    let factor-agrees := quadruple-concat (start = base-s) factor-s normalized
      (ap Ds W ku into-s post-s pasted-path) first-leg-normalized first-leg
      (zero-factorization-at-canonical-initial-leg s y ku)
      (ap (ku = into-s) (start = base-s) e pasted-path (ap Ds W ku into-s post-s)
        (all-paths-equal-is-contr Ds terminal-s ku into-s e pasted-path))
      (ap-concat Ds W ku k-into into-s post-s image d)
      (ap (middle-left = base-s) (start = base-s) path-to-base factor-k
        (concat W start middle-left base-s path-to-middle)
        (rev (middle-left = base-s) factor-k path-to-base
          (zero-factorization-at-canonical-initial-leg s y k-into))) in
    let left-edge := concat W start middle-left middle-right path-to-middle a-center in
    let right-edge := concat W start after-assoc middle-right a pre-factor-t in
    let nat-left := ap Dt W u into-t (\ v → post-s (pre-z v)) c in
    let nat-right := ap Dt W u into-t (\ v → pre-y (post-t v)) c in
    let left-to-right := quadruple-concat (start = middle-right) left-edge
      (concat W start middle-left middle-right nat-left a-center)
      (concat W start after-assoc middle-right a nat-right)
      (concat W start after-assoc middle-right a pre-c-image)
      right-edge
      (concat-eq-left W start middle-left middle-right path-to-middle nat-left
        (rev-ap-comp Dt Ds W u into-t pre-z post-s c) a-center)
      (nat-htpy Dt W (\ v → post-s (pre-z v)) (\ v → pre-y (post-t v)) assoc u into-t c)
      (concat-eq-right W start after-assoc middle-right a nat-right pre-c-image
        (ap-comp Dt V W u into-t post-t pre-y c))
      (concat-eq-right W start after-assoc middle-right a pre-c-image pre-factor-t
        (ap ((post-t u) = base-t) (after-assoc = middle-right) c-image factor-t
          (ap V W (post-t u) base-t pre-y)
          (rev ((post-t u) = base-t) factor-t c-image
            (zero-factorization-at-canonical-initial-leg t y u)))) in
    let expanded := concat W start middle-left base-s path-to-middle
      (concat W middle-left middle-right base-s a-center absorb-k) in
    let target := triple-concat W start after-assoc middle-right base-s a pre-factor-t absorb-k in
    quintuple-concat (start = base-s) factor-s first-leg expanded
      (concat W start middle-right base-s left-edge absorb-k)
      (concat W start middle-right base-s right-edge absorb-k) target
      factor-agrees
      (concat-eq-right W start middle-left base-s path-to-middle factor-k recovery-k
        (rev (middle-left = base-s) recovery-k factor-k (section-preconcat W middle-left middle-right base-s a-center factor-k)))
      (rev-associative-concat W start middle-left middle-right base-s path-to-middle a-center absorb-k)
      (concat-eq-left W start middle-right base-s left-edge right-edge left-to-right absorb-k)
      (associative-concat W start after-assoc middle-right base-s a pre-factor-t absorb-k)

#def precompose-zero-morphism-composite uses (extext A seg-A z zero-z)
  ( s t u y : A)
  ( k : hom A s t)
  ( h : hom A t u)
  : let W := hom A s y in
    let V := hom A t y in
    let pre := comp-is-segal A seg-A s t y k in
    let kh := comp-is-segal A seg-A s t u k h in
    let zero-u := zero-morphism A seg-A z zero-z u y in
    let zero-t := zero-morphism A seg-A z zero-z t y in
    let zero-s := zero-morphism A seg-A z zero-z s y in
    let h-zero := comp-is-segal A seg-A t u y h zero-u in
    let kh-zero := comp-is-segal A seg-A s u y kh zero-u in
    precompose-zero-morphism extext A seg-A z zero-z s u y kh =
      triple-concat W kh-zero (pre h-zero) (pre zero-t) zero-s
        (associative-is-segal extext A seg-A s t u y k h zero-u)
        (ap V W h-zero zero-t pre (precompose-zero-morphism extext A seg-A z zero-z t u y h))
        (precompose-zero-morphism extext A seg-A z zero-z s t y k)
  :=
    let W := hom A s y in
    let V := hom A t y in
    let D := hom A s z in
    let out := first (first zero-z y) in
    let into-zero := first (second zero-z u) in
    let zero-u := zero-morphism A seg-A z zero-z u y in
    let zero-t := zero-morphism A seg-A z zero-z t y in
    let zero-s := zero-morphism A seg-A z zero-z s y in
    let kh := comp-is-segal A seg-A s t u k h in
    let pre := comp-is-segal A seg-A s t y k in
    let post := postcomp-is-segal A seg-A z y out s in
    let h-into := comp-is-segal A seg-A t u z h into-zero in
    let kh-into := comp-is-segal A seg-A s u z kh into-zero in
    let k-h-into := comp-is-segal A seg-A s t z k h-into in
    let left := post kh-into in
    let mid-left := post k-h-into in
    let h-into-out := comp-is-segal A seg-A t z y h-into out in
    let mid-right := pre h-into-out in
    let h-zero := comp-is-segal A seg-A t u y h zero-u in
    let right := pre h-zero in
    let paired := comp-is-segal A seg-A s u y kh zero-u in
    let pre-zero-t := pre zero-t in
    let a := associative-is-segal extext A seg-A s u z y kh into-zero out in
    let b := associative-is-segal extext A seg-A s t u y k h zero-u in
    let p := ap D W kh-into k-h-into post (associative-is-segal extext A seg-A s t u z k h into-zero) in
    let q := associative-is-segal extext A seg-A s t z y k h-into out in
    let a-h := associative-is-segal extext A seg-A t u z y h into-zero out in
    let r := ap V W h-into-out h-zero pre a-h in
    let r-back := rev W mid-right right r in
    let factor-left := zero-morphism-factorization A seg-A z zero-z s y kh-into out in
    let factor-mid := zero-morphism-factorization A seg-A z zero-z s y k-h-into out in
    let factor-h := zero-morphism-factorization A seg-A z zero-z t y h-into out in
    let absorb-k := precompose-zero-morphism extext A seg-A z zero-z s t y k in
    let absorb-h := precompose-zero-morphism extext A seg-A z zero-z t u y h in
    let actual := precompose-zero-morphism extext A seg-A z zero-z s u y kh in
    let h-factor-whiskered := ap V W h-into-out zero-t pre factor-h in
    let h-absorb-whiskered := ap V W h-zero zero-t pre absorb-h in
    let tail := concat W mid-right pre-zero-t zero-s h-factor-whiskered absorb-k in
    let target := triple-concat W paired right pre-zero-t zero-s b h-absorb-whiskered absorb-k in
    let h-assoc-whiskered := ap V W h-zero h-into-out pre (rev V h-into-out h-zero a-h) in
    let h-whiskered-normalized := concat W right mid-right pre-zero-t r-back h-factor-whiskered in
    let h-normalized := concat (right = pre-zero-t) h-absorb-whiskered
      (concat W right mid-right pre-zero-t
        (ap V W h-zero h-into-out pre (rev V h-into-out h-zero a-h)) h-factor-whiskered)
      (concat W right mid-right pre-zero-t r-back h-factor-whiskered)
      (ap-concat V W h-zero h-into-out zero-t pre (rev V h-into-out h-zero a-h) factor-h)
      (concat-eq-left W right mid-right pre-zero-t h-assoc-whiskered r-back
        (ap-rev V W h-into-out h-zero pre a-h) h-factor-whiskered) in
    let target-normalized := concat W paired right zero-s b (concat W right mid-right zero-s r-back tail) in
    let target-tail := concat W right pre-zero-t zero-s h-absorb-whiskered absorb-k in
    let target-tail-normalized := concat W right mid-right zero-s r-back tail in
    let target-agrees := concat-eq-right W paired right zero-s b
      (concat W right pre-zero-t zero-s h-absorb-whiskered absorb-k)
      (concat W right mid-right zero-s r-back tail)
      (concat (right = zero-s) target-tail
        (concat W right pre-zero-t zero-s h-whiskered-normalized absorb-k) target-tail-normalized
        (concat-eq-left W right pre-zero-t zero-s h-absorb-whiskered h-whiskered-normalized h-normalized absorb-k)
        (associative-concat W right mid-right pre-zero-t zero-s r-back h-factor-whiskered absorb-k)) in
    let mid-normalized := concat W mid-left mid-right zero-s q tail in
    let factor-agrees := whisker-zero-factorization-at-canonical-initial-leg s t y k h-into in
    let contraction := all-elements-equal-is-contr D (second zero-z s) kh-into (first (second zero-z s)) in
    let contraction-mid := all-elements-equal-is-contr D (second zero-z s) k-h-into (first (second zero-z s)) in
    let assoc-kh := associative-is-segal extext A seg-A s t u z k h into-zero in
    let lifted := concat D kh-into k-h-into (first (second zero-z s)) assoc-kh contraction-mid in
    let normalize-left := zero-factorization-at-canonical-initial-leg s y kh-into in
    let contraction-mid-image := ap D W k-h-into (first (second zero-z s)) post contraction-mid in
    let normalize-mid := zero-factorization-at-canonical-initial-leg s y k-h-into in
    let to-mid := quadruple-concat (left = zero-s) factor-left (ap D W kh-into (first (second zero-z s)) post contraction)
      (ap D W kh-into (first (second zero-z s)) post lifted)
      (concat W left mid-left zero-s p (ap D W k-h-into (first (second zero-z s)) post contraction-mid))
      (concat W left mid-left zero-s p factor-mid)
      normalize-left
      (ap (kh-into = first (second zero-z s)) (left = zero-s) contraction lifted
        (ap D W kh-into (first (second zero-z s)) post)
        (all-paths-equal-is-contr D (second zero-z s) kh-into (first (second zero-z s)) contraction lifted))
      (ap-concat D W kh-into k-h-into (first (second zero-z s)) post assoc-kh contraction-mid)
      (concat-eq-right W left mid-left zero-s p contraction-mid-image factor-mid
        (rev (mid-left = zero-s) factor-mid contraction-mid-image normalize-mid)) in
    let short := concat W left paired right a b in
    let pq := concat W left mid-left mid-right p q in
    let long := concat W left mid-left right p (concat W mid-left mid-right right q r) in
    let long-grouped := concat W left mid-right right pq r in
    let end-tail := concat W right mid-right zero-s r-back tail in
    let pentagon := segal-associator-pentagon extext A seg-A s t u z y k h into-zero out in
    let pentagon-with-tail := concat-eq-left W left right zero-s short long pentagon end-tail in
    let cancel-r := triple-concat (left = zero-s) (concat W left right zero-s long end-tail)
      (concat W left right zero-s (concat W left mid-right right pq r) end-tail)
      (concat W left mid-right zero-s pq (concat W mid-right right zero-s r end-tail))
      (concat W left mid-right zero-s pq tail)
      (concat-eq-left W left right zero-s long long-grouped (rev-associative-concat W left mid-left mid-right right p q r) end-tail)
      (associative-concat W left mid-right right zero-s pq r end-tail)
      (concat-eq-right W left mid-right zero-s pq (concat W mid-right right zero-s r end-tail) tail (section-preconcat W mid-right right zero-s r tail)) in
    let a-then-target := concat W left paired zero-s a target in
    let a-target-normalized := concat W left paired zero-s a target-normalized in
    let target-to-factor := quintuple-concat (left = zero-s) a-then-target a-target-normalized
      (concat W left right zero-s short end-tail) (concat W left right zero-s long end-tail)
      (concat W left mid-right zero-s pq tail) (concat W left mid-left zero-s p mid-normalized)
      (concat-eq-right W left paired zero-s a target target-normalized target-agrees)
      (rev-associative-concat W left paired right zero-s a b end-tail)
      pentagon-with-tail cancel-r
      (associative-concat W left mid-left mid-right zero-s p q tail) in
    let compare := triple-concat (left = zero-s) factor-left
      (concat W left mid-left zero-s p factor-mid) (concat W left mid-left zero-s p mid-normalized) a-then-target
      to-mid (concat-eq-right W left mid-left zero-s p factor-mid mid-normalized factor-agrees)
      (rev (left = zero-s) a-then-target (concat W left mid-left zero-s p mid-normalized) target-to-factor) in
    concat (paired = zero-s) actual (concat W paired left zero-s (rev W left paired a) a-then-target) target
      (concat-eq-right W paired left zero-s (rev W left paired a) factor-left a-then-target compare)
      (retraction-preconcat W left paired zero-s a target)

#end composite-precomposition-absorption
```
