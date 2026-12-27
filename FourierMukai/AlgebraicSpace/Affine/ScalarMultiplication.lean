/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.AlgebraicSpace.Affine.PowerTorsion
public import FourierMukai.ForMathlib.Algebra.Homology.DerivedCategory.RestrictScalarsLinear
public import StacksFrontier.Homology.Tor.DerivedTensorInvertibleScalar

/-!
# Multiplication by a function of the base, on affine schemes

Let `g : X' ⟶ X` be a morphism of affine schemes with rings of global functions `A'` and `A`, and
let `r ∈ A` with image `r' ∈ A'`.  The functor `- ⊗^L_A A'` sends multiplication by `r` to
multiplication by `r'`.  If a finite module over a Noetherian ring, placed in one degree, is
supported in the zero locus of an ideal, then a power of each element of this ideal annihilates it.

## Main results

* `FourierMukai.AlgebraicSpace.Affine.derivedExtendScalars_map_smul_id`: the functor
  `- ⊗^L_A A'` sends multiplication by `r` to multiplication by `r'`.
* `FourierMukai.AlgebraicSpace.Affine.exists_pow_smul_id_eq_zero`: a power of an element of `I`
  annihilates a finite module supported in `V(I)`.

## References

* [Lan26m] P. Lank, Lemmas 2.6, 2.15 and 2.16.
* [Stacks] The Stacks Project, Tag 07UK.

## Tags

affine scheme, scalar multiplication, support
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space
open AlgebraicGeometry.BigFppfOver

namespace FourierMukai.AlgebraicSpace.Affine

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {U' U : BigFppfOver B S hS}
  [IsAffine ((toScheme B S hS).obj U)] [IsAffine ((toScheme B S hS).obj U')] (g : U' ⟶ U)

omit [IsAffine ((toScheme B S hS).obj U)] [IsAffine ((toScheme B S hS).obj U')] in
/-- The functor `- ⊗^L_A A'` sends multiplication by `r` to multiplication by the image of `r`. -/
theorem derivedExtendScalars_map_smul_id (r : Γ((toScheme B S hS).obj U, ⊤))
    (M : DerivedCategory (ModuleCat.{u} Γ((toScheme B S hS).obj U, ⊤))) :
    (derivedExtendScalars g).map (r • 𝟙 M) =
      (representedAffineCommRingCatHom B S hS g).hom r • 𝟙 _ :=
  ModuleCat.map_smul_id_of_adjunction_restrictScalars _ (derivedExtendRestrictScalarsAdj g) r M

/-- Let `N` be a finite module over a Noetherian ring, placed in degree `n`.  If the corresponding
object is supported in `V(I)`, then a power of each element of `I` annihilates `N`. -/
theorem exists_pow_smul_id_eq_zero [IsNoetherianRing Γ((toScheme B S hS).obj U, ⊤)]
    (N : ModuleCat.{u} Γ((toScheme B S hS).obj U, ⊤))
    [Module.Finite Γ((toScheme B S hS).obj U, ⊤) N] (n : ℤ)
    (I : Ideal Γ((toScheme B S hS).obj U, ⊤)) {r : Γ((toScheme B S hS).obj U, ⊤)} (hr : r ∈ I)
    (h : supp (space U) ((derivedAssociated U).obj
      ((DerivedCategory.singleFunctor _ n).obj N)) ⊆ zeroLocusPoints U I) :
    ∃ e : ℕ, r ^ e • 𝟙 N = 0 := by
  have hx := (supp_subset_zeroLocusPoints_iff U I (IsNoetherian.noetherian I) (Iso.refl _)).1 h n
  let j := ((DerivedCategory.singleFunctorCompHomologyFunctorIso
    (ModuleCat.{u} Γ((toScheme B S hS).obj U, ⊤)) n).app N).toLinearEquiv
  have hN (x : N) : ∃ k : ℕ, r ^ k • x = 0 := by
    obtain ⟨k, hk⟩ := hx (j.symm x)
    refine ⟨k, j.symm.injective ?_⟩
    rw [map_smul, map_zero]
    exact hk _ (Ideal.pow_mem_pow hr k)
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := Γ((toScheme B S hS).obj U, ⊤)) (M := N)
  choose k hk using hN
  refine ⟨s.sup k, ModuleCat.hom_ext (LinearMap.ext_on hs fun x hxs ↦ ?_)⟩
  obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le (Finset.le_sup (f := k) hxs)
  change r ^ s.sup k • x = 0
  rw [hc, add_comm, pow_add, mul_smul, hk, smul_zero]

end FourierMukai.AlgebraicSpace.Affine
