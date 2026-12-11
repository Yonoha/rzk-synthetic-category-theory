# Compatibility of the two unit marks with the absorption zigzag

```rzk
#lang rzk-1

#def reverse-mark-unit-certificate
  ( W : U)
  ( a b : W)
  ( m u : a = b)
  ( hm : m = u)
  : concat W b a b (rev W a b m) u = refl
  :=
    let mark := rev W a b m in
    let T := b = b in
    let C := concat W b a b mark in
    concat T (C u) (C m) refl
      (ap (a = b) T u m C (rev (a = b) m u hm))
      (left-inverse-concat W a b m)

#def marked-unit-zigzag-certificate-on-paths
  ( W : U)
  ( a b c : W)
  ( m u : a = b)
  ( n v : c = b)
  ( hm : m = u)
  ( hn : n = v)
  : concat W b a c (rev W a b m) (zig-zag-concat W a b c u v) = rev W c b n
  :=
    let right := rev W c b v in
    let markL := rev W a b m in
    let markR := rev W c b n in
    let midL := concat W b a b markL u in
    let midR := concat W b c b markR v in
    let act := \ (k : b = b) → concat W b b c k right in
    let baseL := reverse-mark-unit-certificate W a b m u hm in
    let baseR := reverse-mark-unit-certificate W c b n v hn in
    let combined := concat W b a c markL (concat W a b c u right) in
    let reversed := concat (b = c) (act refl) (act midR) markR
      (ap (b = b) (b = c) refl midR act (rev (b = b) midR refl baseR))
      (append-and-reverse-path W b c b markR v) in
    triple-concat (b = c) combined (act midL) (act refl) markR
      (rev-associative-concat W b a b c markL u right)
      (ap (b = b) (b = c) midL refl act baseL)
      reversed

#def change-two-ends-of-unit-zigzag
  ( W : U)
  ( a b c : W)
  ( m u : a = b)
  ( n v : c = b)
  ( hm : m = u)
  ( hn : n = v)
  : zig-zag-concat W a b c u v = zig-zag-concat W a b c m n
  :=
    let Z := zig-zag-concat W a b c in
    let P := a = c in
    concat P (Z u v) (Z m v) (Z m n)
      (ap (a = b) P u m (\ (w : a = b) → Z w v) (rev (a = b) m u hm))
      (ap (c = b) P v n (Z m) (rev (c = b) n v hn))

#def marked-unit-zigzag-certificate-is-absorption-certificate
  ( W : U)
  ( a b c : W)
  ( m u : a = b)
  ( n v : c = b)
  ( hm : m = u)
  ( hn : n = v)
  : marked-unit-zigzag-certificate-on-paths W a b c m u n v hm hn =
    zigzag-certificate-from-specified-absorption W a b c m n
      (zig-zag-concat W a b c u v) (change-two-ends-of-unit-zigzag W a b c m u n v hm hn)
  :=
    let E := \ (u' : a = b) (v' : c = b) (hm' : m = u') (hn' : n = v') →
      marked-unit-zigzag-certificate-on-paths W a b c m u' n v' hm' hn' =
      zigzag-certificate-from-specified-absorption W a b c m n
        (zig-zag-concat W a b c u' v') (change-two-ends-of-unit-zigzag W a b c m u' n v' hm' hn') in
    let base := ind-path W a
      (\ b' m' → (c' : W) → (n' : c' = b') →
        marked-unit-zigzag-certificate-on-paths W a b' c' m' m' n' n' refl refl =
        zigzag-certificate-from-specified-absorption W a b' c' m' n'
          (zig-zag-concat W a b' c' m' n')
          (change-two-ends-of-unit-zigzag W a b' c' m' m' n' n' refl refl))
      (\ c' n' → ind-path-end W a
        (\ c'' n'' →
          marked-unit-zigzag-certificate-on-paths W a a c'' refl refl n'' n'' refl refl =
          zigzag-certificate-from-specified-absorption W a a c'' refl n''
            (zig-zag-concat W a a c'' refl n'')
            (change-two-ends-of-unit-zigzag W a a c'' refl refl n'' n'' refl refl))
        refl c' n') b m c n in
    ind-path (a = b) m
      (\ u' hm' → (v' : c = b) → (hn' : n = v') → E u' v' hm' hn')
      (\ v' hn' → ind-path (c = b) n (\ v'' hn'' → E m v'' refl hn'') base v' hn')
      u hm v hn
```
