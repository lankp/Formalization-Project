/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/Fibres/BertiniFamilyDivisors.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.Descent.EffectiveEpi.QuasicoherentSectionsEqualizer.GlobalSections
public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import SchemeTheory.ChowHomologyAndChernClasses.ZeroSchemePullback.Basic
public import SchemeTheory.Divisors.RegularSectionCorrespondence
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Families of divisors cut out by a linear system

A finite dimensional space `V` of sections of an invertible module `L` on a scheme `X` over a
field `k` cuts out a family of divisors on `X`. Taking the coordinates with respect to a basis
`v₁, …, v_r` of `V` as parameters, the family is the zero scheme of one *universal section* on
the relative affine space `𝔸^r_X = 𝔸^r_k ×_k X`, and the divisor attached to a vector of
`V ⊗_k k'` is the fibre of that universal divisor over the corresponding `k'`-point of `𝔸^r_k`.
This is the standing situation of the Bertini theorems.

## Main definitions

* `DCAG.Bertini.globalSections` is `Γ(X, L)` as a `k`-vector space, for `X` a scheme over `k`.
* `DCAG.Bertini.FamilyDivisors.universalSection` is `s_univ = Σᵢ xᵢ ψ(vᵢ)`, a section of
  `pr₂^* L` on `𝔸^r_X`, and `DCAG.Bertini.FamilyDivisors.universalDivisor` is its zero
  scheme `H_univ = Z(s_univ)`.
* `DCAG.Bertini.FamilyDivisors.specializedSection` is `ψ(v) = Σᵢ aᵢ ψ(vᵢ)` on `X_{k'}` and
  `DCAG.Bertini.FamilyDivisors.specializedDivisor` is `H_v = Z(ψ(v))`.
* `DCAG.Bertini.FamilyDivisors.ForGeneral` says that a property of vectors of `V ⊗_k k'`
  holds for general `v`, that is, at every field-valued point of one nonempty open of `𝔸^r_k`.

## Implementation notes

Global sections of a sheaf of modules carry no `k`-module structure in Mathlib, so one is
supplied by restricting scalars along the ring map `k → Γ(X, 𝒪_X)` of the structure morphism;
this is `globalSections`, and the carrier of `globalSections k f L` is the carrier of
`Γ(L, ⊤)`, so `FamilyDivisors.sectionOf` needs no transport.

The parameter space is Mathlib's relative affine space `𝔸(ι; X)` for `ι` the basis index set
lifted to the universe of the scheme, which is `𝔸^r_k ×_k X` by
`AlgebraicGeometry.AffineSpace.isPullback_map`. A `k'`-point of `𝔸^r_k` is recorded by its
coordinate tuple `a : Fin r → k'`, which is the same data as the vector `Σᵢ aᵢ ⊗ vᵢ` of
`V ⊗_k k'`; `ForGeneral` quantifies over tuples and states the property of the vector. Its
defining open is a single open of `𝔸^r_k`, not an open chosen for each extension separately.

The fibre `H_{univ, v}` is taken as the scheme-theoretic inverse image
`Scheme.IdealSheafData.comap` along the morphism `X_{k'} → 𝔸^r_X` classifying the point, so
that the fibre identity is an equality of quasi-coherent ideal sheaves on `X_{k'}` rather than
an isomorphism of closed subschemes; `AlgebraicGeometry.Scheme.IdealSheafData.comapIso` turns
it into the cartesian square. The proof is the base change of a zero scheme
([Stacks, Tag 0B6Y]) composed with the invariance of a zero scheme under an isomorphism of the
module carrying the section, which absorbs the comparison `f^* q^* L ≅ (f ≫ q)^* L`.

## References

* [Stacks Project, Tag 0G47](https://stacks.math.columbia.edu/tag/0G47)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

universe u v

namespace DCAG.Bertini

/-- The ring map `k → Γ(X, 𝒪_X)` on global sections induced by the structure morphism of a
scheme over `k`. -/
def baseRingHom (k : Type u) [CommRing k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) :
    k →+* (X.ringCatSheaf.obj.obj (op ⊤)) :=
  ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop).hom

/-- The global sections `Γ(X, L)` of a sheaf of modules on a scheme over `k`, as a
`k`-module: the scalars of the `Γ(X, 𝒪_X)`-module of global sections are restricted along
`baseRingHom`. -/
@[ega "I 2.2.5"]
def globalSections (k : Type u) [CommRing k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
    (L : X.Modules) : ModuleCat.{u} k :=
  (ModuleCat.restrictScalars (baseRingHom k f)).obj (L.val.obj (op ⊤))

end DCAG.Bertini

end
