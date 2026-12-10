# Initial, final, and zero objects

In a Segal type, initiality and finality each transfer along an isomorphism.
In particular, given an initial object and a final object, an isomorphism
between them makes the final object zero. If the final object is zero, it
is initial, so the two objects are isomorphic by uniqueness of initial
objects. This uses the zero-object condition of Lurie's *Higher Algebra*,
Definition 1.1.1.1.

The transfer steps use extension extensionality through the corresponding
sHoTT results. The uniqueness step uses only the Segal condition.
For example, the nerve of finite pointed sets has a zero object given by
the singleton, and different singleton representatives are isomorphic.

```rzk
#lang rzk-1

#def is-zero-object-iso-is-zero-object
  ( extext : ExtExt)
  ( A : U)
  ( seg-A : is-segal A)
  ( a b : A)
  ( zero-a : is-zero-object A a)
  ( iso-a-b : Iso A seg-A a b)
  : is-zero-object A b
  :=
    ( is-initial-iso-is-initial extext A seg-A a b (first zero-a) iso-a-b
    , is-final-iso-is-final extext A seg-A a b (second zero-a) iso-a-b)

#def is-zero-object-final-iso-initial
  ( extext : ExtExt)
  ( A : U)
  ( seg-A : is-segal A)
  ( a b : A)
  ( initial-a : is-initial A a)
  ( final-b : is-final A b)
  ( iso-a-b : Iso A seg-A a b)
  : is-zero-object A b
  :=
    ( is-initial-iso-is-initial extext A seg-A a b initial-a iso-a-b
    , final-b)

#def iso-initial-zero-object
  ( A : U)
  ( seg-A : is-segal A)
  ( a b : A)
  ( initial-a : is-initial A a)
  ( zero-b : is-zero-object A b)
  : Iso A seg-A a b
  := iso-initial A seg-A a b initial-a (first zero-b)
```
