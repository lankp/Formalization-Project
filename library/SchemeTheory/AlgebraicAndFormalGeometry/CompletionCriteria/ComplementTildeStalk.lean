/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FormalGeometry/CompletionCriteria/ComplementTildeStalk.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.SheavesOnSpaces.Category.ModuleCat.Sheaf.PullbackStalkColimit
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.AlgebraicAndFormalGeometry.IdealPowerQuotient
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.CoherentFinitePresentation
public import SchemeTheory.PropertiesOfSchemes.SubmoduleCompleteLattice
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import SchemeTheory.LocalCohomology.LocalCohomology.PushforwardCoherence.TildeStalkPrime
public import SchemeTheory.PropertiesOfSchemes.RestrictStalkDepth
public import SchemeTheory.LocalCohomology.LowDegree.ExactSequence

/-!
# The stalks on the open complement of the sheaf associated to a module

Fix an algebraization situation: a Noetherian ring `A` with ideals `I ⊆ 𝔞`, the affine scheme
`X = Spec(A)` and the open complement `U = X ∖ V(𝔞)`. For an `A`-module `N` the quasi-coherent
sheaf `Ñ` on `X` restricts to a sheaf `Ñ|_U` of `𝒪_U`-modules, and this file computes its stalks:
at a point `y` of `U` lying over the prime `𝔭 ⊆ A`, the stalk of `Ñ|_U` at `y` is the
localization `N_𝔭`, semilinearly over the identification `𝒪_{U,y} ≅ A_𝔭` of the local ring of `U`
at `y` with the localization of `A` at `𝔭`.

The computation is a composite of two identifications, which between them account for the two
halves of that identification of rings.

* Restricting to an open does not change a stalk: the stalk of `Ñ|_U` at `y` is the stalk of `Ñ`
  at the image of `y` in `X`, semilinearly over `𝒪_{U,y} ≅ 𝒪_{X,𝔭}`. That identification of
  local rings is inverse to the stalk map of the open immersion `U ⟶ X`, over which the
  comparison of stalks of modules is semilinear.
* On an affine scheme the stalk of `M̃` at a prime `𝔭` is the localization `M_𝔭`, because the germ
  map `M → M̃_𝔭` is a localization of modules at the complement of `𝔭`. That identification is
  linear over the base ring, while the two rings acting are the local ring `𝒪_{Spec R, 𝔭}` and
  `R_𝔭`, both localizations of `R` at the complement of `𝔭`; and an additive bijection between
  modules over two such localizations which is linear over `R` is automatically semilinear over
  the canonical isomorphism of the two localizations.

## Main definitions

* `DCAG.Algebraization.tildeStalkAddEquiv` — on an affine scheme, the stalk of `M̃` at a prime
  `𝔭` is the localization `M_𝔭`, as an additive equivalence; this is
  `AlgebraicGeometry.tildeStalkLinearEquiv` with its linearity over the base ring forgotten.

## Main results

* `DCAG.Algebraization.smul_eq_of_isLocalization` — an additive bijection from a module over a
  ring receiving `A` to a module over a localization of `A`, linear over `A`, is semilinear over
  any isomorphism of those two rings commuting with the maps from `A`.
* `DCAG.Algebraization.tildeStalkAddEquiv_smul` and
  `DCAG.Algebraization.complementTildeStalkAddEquiv_smul` — the semilinearity of the two
  halves, over `AlgebraicGeometry.Spec.stalkIso` and over
  `AlgebraicGeometry.Scheme.Opens.stalkIso` respectively.

## Implementation notes

Only one of the two localizations is used as such in the proof of semilinearity: an element of
the local ring `𝒪_{Spec R, 𝔭}` is carried over by the ring isomorphism and written as a fraction
in `R_𝔭`, so no localization instance on the stalk itself is needed, and the hypothesis of
`DCAG.Algebraization.smul_eq_of_isLocalization` is correspondingly one-sided.

A point of `Spec R` can be spelled either as a point of the underlying space or as a prime ideal
of `R`, and the two spellings agree only after unfolding `Spec`, which instance resolution does
not do. The module structure of the stalk of a module on a scheme over the stalk of the structure
sheaf is indexed by the first spelling, and the `tilde` construction by the second, so the two
cannot be mixed in one statement; `DCAG.Algebraization.tildeStalkModule` is the former read at
the latter spelling, and is a local instance, Mathlib's being the global one. For the same reason
the statements below name the point of `X` under `y` as `S.U.ι.base y` rather than as
`DCAG.Algebraization.underlyingPrime S y`: the two are definitionally equal, but a stalk at one
and a stalk at the other are identified only through the colimit defining the stalk, which is
expensive.

## References

* [Stacks Project, Tag 01BH](https://stacks.math.columbia.edu/tag/01BH), clause (3).
* [Stacks Project, Tag 01I9](https://stacks.math.columbia.edu/tag/01I9)
* [Stacks Project, Tag 0EHC](https://stacks.math.columbia.edu/tag/0EHC)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory

universe u

namespace DCAG.Algebraization

/-! ### Semilinearity of a map which is linear over the base -/

/-- **An additive bijection which is linear over the base is semilinear over the localizations.**
Let `B` and `C` be rings receiving `A`, with `C` a localization of `A` at a submonoid `q`, let
`σ : B ≃+* C` be an isomorphism commuting with the two maps from `A`, and let `e : M ≃+ P` be an
additive bijection from a `B`-module to a `C`-module which is linear for the two actions of `A`.
Then `e` is semilinear over `σ`.

An element `b` of `B` has `σ b = r / s` with `s ∈ q`; multiplying by the image of `s`, which is a
unit of `C` and therefore acts invertibly on `P`, reduces the identity to the assumed
`A`-linearity. Note that `B` itself is not assumed to be a localization of `A`: the presentation
of `σ b` as a fraction is read off in `C` and transported back along `σ`. -/
theorem smul_eq_of_isLocalization {A : Type u} [CommRing A] {q : Submonoid A}
    {B : Type*} [CommRing B] {C : Type*} [CommRing C] [Algebra A C] [IsLocalization q C]
    {M : Type*} [AddCommGroup M] [Module B M] {P : Type*} [AddCommGroup P] [Module C P]
    (gB : A →+* B) (σ : B ≃+* C) (hσ : ∀ a : A, σ (gB a) = algebraMap A C a)
    (e : M ≃+ P) (he : ∀ (a : A) (m : M), e (gB a • m) = algebraMap A C a • e m)
    (b : B) (m : M) : e (b • m) = σ b • e m := by
  obtain ⟨r, s, hrs⟩ := IsLocalization.exists_mk'_eq q (σ b)
  have hsb : gB (s : A) * b = gB r := by
    refine σ.injective ?_
    rw [map_mul, hσ, hσ, ← hrs]
    exact IsLocalization.mk'_spec' C r s
  have hL : algebraMap A C (s : A) • e (b • m) = algebraMap A C r • e m := by
    rw [← he (s : A) (b • m), ← mul_smul, hsb]
    exact he r m
  have hR : algebraMap A C (s : A) • (σ b • e m) = algebraMap A C r • e m := by
    rw [smul_smul, ← hσ (s : A), ← map_mul, hsb, hσ]
  exact (IsLocalization.map_units C s).smul_left_cancel.mp (hL.trans hR.symm)

/-! ### The stalk of `M̃` at a prime of an affine scheme -/

/-- The stalk of `M̃` at a prime `𝔭` of `R` is a module over the local ring of `Spec R` at `𝔭`.
This is the module structure carried by the stalk of any module on a scheme, with the point of
`Spec R` spelled as a prime ideal of `R`, which is the spelling the `tilde` construction uses. -/
@[instance_reducible]
def tildeStalkModule {R : CommRingCat.{u}} (M : ModuleCat.{u} R) (x : PrimeSpectrum R) :
    Module ↑((Spec R).presheaf.stalk x) ↑((AlgebraicGeometry.tilde M).presheaf.stalk x) :=
  Scheme.Modules.instModuleStalk (AlgebraicGeometry.tilde M) x

attribute [local instance] tildeStalkModule

section Tilde

variable {R : CommRingCat.{u}} (M : ModuleCat.{u} R) (x : PrimeSpectrum R)

/-- **The stalk of `M̃` at a prime `𝔭` is the localization `M_𝔭`**, as an additive equivalence.
This is `AlgebraicGeometry.tildeStalkLinearEquiv`, which states the same identification as an
`R`-linear equivalence in the other direction, with its linearity forgotten; the semilinearity
over the local ring of `Spec R` at `𝔭` is recovered below. -/
def tildeStalkAddEquiv :
    ↑((AlgebraicGeometry.tilde M).presheaf.stalk x) ≃+
      LocalizedModule x.asIdeal.primeCompl (M : Type u) :=
  (AlgebraicGeometry.tildeStalkLinearEquiv M x).symm.toAddEquiv

/-- **The identification of the local ring of `Spec R` at `𝔭` with `R_𝔭` commutes with the two
maps from `R`**: the structure map of the stalk is the germ at `𝔭` of the image of an element of
`R` in the global sections, and the identification carries it to the localization map. -/
theorem specStalkIso_toStalk (a : ↑R) :
    (Spec.stalkIso R x).commRingCatIsoToRingEquiv ((StructureSheaf.toStalk R x).hom a) =
      algebraMap ↑R (Localization.AtPrime x.asIdeal) a := by
  have h : CommRingCat.ofHom (algebraMap ↑R (Localization.AtPrime x.asIdeal)) ≫
      (Spec.stalkIso R x).inv = StructureSheaf.toStalk R x := by
    rw [Spec.algebraMap_stalkIso_inv, Scheme.ΓSpecIso_inv]
    exact StructureSheaf.algebraMap_germ ⊤ x trivial
  have h2 := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h) a
  exact (congrArg (fun t => (Spec.stalkIso R x).commRingCatIsoToRingEquiv t) h2.symm).trans
    ((Spec.stalkIso R x).commRingCatIsoToRingEquiv.apply_symm_apply _)

/-- **The identification of the stalk of `M̃` at `𝔭` with `M_𝔭` is semilinear** over the
identification `𝒪_{Spec R, 𝔭} ≅ R_𝔭` of rings.

The identification is `R`-linear, and the `R`-actions on both sides are the restrictions of the
actions of the two localizations along their maps from `R`, so
`DCAG.Algebraization.smul_eq_of_isLocalization` applies. -/
theorem tildeStalkAddEquiv_smul (b : ↑((Spec R).presheaf.stalk x))
    (m : ↑((AlgebraicGeometry.tilde M).presheaf.stalk x)) :
    tildeStalkAddEquiv M x (b • m) =
      (Spec.stalkIso R x).commRingCatIsoToRingEquiv b • tildeStalkAddEquiv M x m := by
  refine smul_eq_of_isLocalization (q := x.asIdeal.primeCompl)
    (show ↑R →+* ↑((Spec R).presheaf.stalk x) from (StructureSheaf.toStalk R x).hom) _
    (specStalkIso_toStalk x) (tildeStalkAddEquiv M x) (fun a m => ?_) b m
  have h1 : (show ↑R →+* ↑((Spec R).presheaf.stalk x) from
      (StructureSheaf.toStalk R x).hom) a • m = a • m := rfl
  have h2 : tildeStalkAddEquiv M x (a • m) = a • tildeStalkAddEquiv M x m :=
    (AlgebraicGeometry.tildeStalkLinearEquiv M x).symm.map_smul a m
  rw [h1, h2, IsScalarTower.algebraMap_smul]

end Tilde

end DCAG.Algebraization

end
