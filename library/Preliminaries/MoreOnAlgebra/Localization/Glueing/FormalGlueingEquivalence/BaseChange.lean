/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Localization/Glueing/FormalGlueingEquivalence/BaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.CommutativeAlgebra.Localization.Glueing.FormalGlueingCategory.GlueingDatum
public import Preliminaries.MoreOnAlgebra.Localization.Glueing.FormalGlueingCategory.Adjunction
public import Preliminaries.MoreOnAlgebra.Localization.Glueing.FormalGlueingComplex.Basic
public import Preliminaries.MoreOnAlgebra.Localization.Glueing.FormalGlueingComplex.Exact
public import Preliminaries.CommutativeAlgebra.Cech.Substrate
public import Preliminaries.MoreOnAlgebra.Localization.Glueing.FormalGlueingFlatIsomorphism
public import Preliminaries.CommutativeAlgebra.Localization.Glueing.IdealPowerTorsion
public import Preliminaries.CommutativeAlgebra.Localization.Glueing.Modules
public import Preliminaries.SheavesOnSpaces.Glueing.Sheaf
public import Preliminaries.SheavesOnSpaces.Glueing.MapGluing
public import Preliminaries.MoreOnAlgebra.Localization.Glueing.FormalGlueingEquivalence.UnitIdeal
import all Preliminaries.MoreOnAlgebra.Localization.Glueing.FormalGlueingEquivalence.UnitIdeal
import all Preliminaries.MoreOnAlgebra.Localization.Glueing.FormalGlueingEquivalence.LeftQuasiInverse

/-!
# Formal glueing of module categories: base change

Flat base change carries module glueing data for `R → S` to module glueing data for the
base-changed map `R' → S ⊗[R] R'`, compatibly with both `Can` and `H⁰`. This file constructs the
two natural isomorphisms making the squares of the canonical diagram commute.

It then begins the general case of the formal glueing theorem: the local components of the counit
of compatible sections are bijective, and its generic component is injective and becomes
bijective after localization away from each `fᵢ`.

## Implementation notes

For base change, the middle vertical functor is characterized componentwise: its generic module
is scalar extension along `S → S ⊗[R] R'`, its local module at `fᵢ` is scalar extension along
`R[1/fᵢ] → R'[1/fᵢ]`, and these identifications intertwine its action on every morphism with
scalar extension. Canonical base-change comparisons for the generic localization, the
generic/local tensor product, and the local/local overlaps are specified on their generators,
and the two families of overlap isomorphisms are required to commute with those comparisons.
Commutativity of each square of functors is expressed by a natural isomorphism. All module
categories are taken in a common universe large enough for the rings involved.

## References

* [Stacks Project, Tag 05EQ](https://stacks.math.columbia.edu/tag/05EQ)
-/

/-! ### Formal glueing of module categories -/

section

@[expose] public section

open CategoryTheory FormalGlueing TensorProduct

namespace FormalGlueing

universe u v w

variable {R : Type u} [CommRing R] (S : Type v) [CommRing S] [Algebra R S]
variable {r : ℕ} (f : Fin r → R)

attribute [local instance] FormalGlueing.restrictScalars_isScalarTower

private theorem localCounit_bijective
    (X : ModuleGlueingDatum.{u, v, w} S f (localizationComparisons f)) (i : Fin r) :
    Function.Bijective (FormalGlueing.sectionsLocalCounit S f X i) :=
  FormalGlueing.sectionsLocalCounit_bijective_of_isLocalized S f X i
    (FormalGlueing.sectionsLocalProjection_isLocalized S f X i)

-- Elaborating the scalar restrictions of glueing data needs a larger budget.
private theorem canonicalAlpha_eq_zero_of_genericCounit_eq_zero
    (X : ModuleGlueingDatum.{u, v, w} S f (localizationComparisons f))
    (z : S ⊗[R] FormalGlueing.sections S f X) (hz : FormalGlueing.sectionsGenericCounit S f X z = 0)
    (i : Fin r) :
    canonicalAlpha S f (ModuleCat.of R (FormalGlueing.sections S f X)) i
      (LocalizedModule.mkLinearMap _ _ z) = 0 := by
  have hc := (FormalGlueing.sectionsCounit S f X).alpha_compatibility i z
  have hz' : (FormalGlueing.sectionsCounit S f X).generic z = 0 := hz
  rw [hz', map_zero, map_zero] at hc
  let e := LinearEquiv.ofBijective (((ModuleCat.restrictScalars
    (algebraMap R (Localization.Away (f i)))).map
      ((FormalGlueing.sectionsCounit S f X).localPiece i)).hom) (localCounit_bijective S f X i)
  have hinj := (LinearEquiv.lTensor S e).injective
  exact hinj (hc.symm.trans (map_zero _).symm)

private theorem canonicalSectionsUnit_bijective (hflat : Module.Flat R S)
    (hq : Function.Bijective
      (Ideal.quotientMap
        ((Ideal.span (Set.range f)).map (algebraMap R S))
        (algebraMap R S) Ideal.le_comap_map))
    (M : ModuleCat.{max u v w} R) :
    Function.Bijective (canonicalToCompatibleSections.{u, v, w} S f M) := by
  let := moduleGlueingCategory.{u, v, w} S f (localizationComparisons f)
  have h : IsIso (canonicalSectionsUnit.{u, v, w} S f) :=
    FormalGlueing.canonicalSectionsUnit_isIso R S f hflat hq
  exact ConcreteCategory.bijective_of_isIso ((canonicalSectionsUnit.{u, v, w} S f).app M)

-- Elaborating the scalar restrictions of glueing data needs a larger budget.
private theorem genericCounit_injective (hflat : Module.Flat R S)
    (hq : Function.Bijective
      (Ideal.quotientMap
        ((Ideal.span (Set.range f)).map (algebraMap R S))
        (algebraMap R S) Ideal.le_comap_map))
    (X : ModuleGlueingDatum.{u, v, w} S f (localizationComparisons f)) :
    Function.Injective (FormalGlueing.sectionsGenericCounit S f X) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  let H := ModuleCat.of R (FormalGlueing.sections S f X)
  let t : compatibleSections S f (localizationComparisons f) (canonicalDatum S f H) :=
    ⟨(z, 0), fun i ↦ (canonicalAlpha_eq_zero_of_genericCounit_eq_zero S f X z hz i).trans
      (by simp; rfl), fun i j ↦ by simp⟩
  obtain ⟨h, hh⟩ := (canonicalSectionsUnit_bijective S f hflat hq H).2 t
  have hg : (1 : S) ⊗ₜ[R] h = z := congrArg (fun x ↦ x.1.1) hh
  have hl i : canonicalLocalMk f H i h = 0 := congrArg (fun x ↦ x.1.2 i) hh
  have h0 : h = 0 := by
    apply Subtype.ext
    apply Prod.ext
    · have := congrArg (FormalGlueing.sectionsGenericCounit S f X) hg
      rw [FormalGlueing.sectionsGenericCounit_tmul, one_smul, hz] at this
      exact this
    · funext i
      have := FormalGlueing.sectionsLocalCounit_mk S f X i h
      rw [hl] at this
      exact this.symm.trans (map_zero _)
  rw [← hg, h0, TensorProduct.tmul_zero]

-- Elaborating the scalar restrictions of glueing data needs a larger budget.
private theorem genericCounit_localized_bijective
    (X : ModuleGlueingDatum.{u, v, w} S f (localizationComparisons f)) (i : Fin r) :
    Function.Bijective ((LocalizedModule.map (Submonoid.powers (algebraMap R S (f i)))
      (FormalGlueing.sectionsGenericCounit S f X)).restrictScalars S) := by
  let M := ModuleCat.of R (FormalGlueing.sections S f X)
  let li := (((ModuleCat.restrictScalars
    (algebraMap R (Localization.Away (f i)))).map
      (ModuleCat.ofHom (FormalGlueing.sectionsLocalCounit S f X i))).hom)
  let e := (canonicalAlpha S f M i).trans
    ((AlgebraTensorModule.congr (LinearEquiv.refl S S)
      (LinearEquiv.ofBijective li (localCounit_bijective S f X i))).trans (X.alpha i).symm)
  have h : (LocalizedModule.map (Submonoid.powers (algebraMap R S (f i)))
      (FormalGlueing.sectionsGenericCounit S f X)).restrictScalars S = e.toLinearMap := by
    apply IsLocalizedModule.ext (Submonoid.powers (algebraMap R S (f i)))
      (LocalizedModule.mkLinearMap _ (S ⊗[R] FormalGlueing.sections S f X))
      (IsLocalizedModule.map_units (LocalizedModule.mkLinearMap
        (Submonoid.powers (algebraMap R S (f i))) X.generic))
    ext m
    apply (X.alpha i).injective
    simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply,
      LocalizedModule.mkLinearMap_apply, LocalizedModule.map_mk,
      LinearEquiv.coe_coe, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply, e]
    exact (FormalGlueing.sectionsCounit S f X).alpha_compatibility i m
  rw [h]
  exact e.bijective

private theorem genericCounit_pow_smul_mem_range
    (X : ModuleGlueingDatum.{u, v, w} S f (localizationComparisons f)) (i : Fin r)
    (x : X.generic) :
    ∃ n : ℕ, algebraMap R S (f i) ^ n • x ∈
      LinearMap.range (FormalGlueing.sectionsGenericCounit S f X) := by
  obtain ⟨y, hy⟩ := (genericCounit_localized_bijective S f X i).2
    (LocalizedModule.mk x 1)
  induction y using LocalizedModule.induction_on with
  | h z s =>
    rw [LinearMap.restrictScalars_apply, LocalizedModule.map_mk] at hy
    obtain ⟨t, ht⟩ := LocalizedModule.mk_eq.mp hy
    obtain ⟨n, hn⟩ := (t * s).2
    refine ⟨n, ⟨(t : S) • z, ?_⟩⟩
    rw [map_smul]
    have ht' : (t : S) • FormalGlueing.sectionsGenericCounit S f X z = ((t : S) * s) • x := by
      simpa [Submonoid.smul_def, mul_smul] using ht
    rw [ht']
    exact congrArg (· • x) hn.symm

end FormalGlueing

end

end
