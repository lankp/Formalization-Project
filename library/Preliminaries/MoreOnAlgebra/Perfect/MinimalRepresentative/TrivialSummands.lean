/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/Perfect/MinimalRepresentative/TrivialSummands.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.Perfect.MinimalRepresentative.ElementarySplitting
import all Preliminaries.MoreOnAlgebra.Perfect.MinimalRepresentative.ElementarySplitting

/-!
# Minimal representatives: isomorphism up to trivial summands

Over a local ring, and then after localizing at a prime, two bounded complexes of finite
projective modules with isomorphic images in the derived category become isomorphic once finite
direct sums of trivial two-term complexes are adjoined to both sides. Lifting the comparison maps to
a principal localization `R_f` with `f ∉ p` gives `exists_away_iso_biprod_trivial_complexes`
([stacks 0F9V]).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CochainComplex.DerivedExtensionScalars

open scoped TensorProduct ChangeOfRings

universe u v

attribute [local instance] HasDerivedCategory.standard

namespace DCAG.Perfect

set_option backward.isDefEq.respectTransparency false in
private theorem extendScalarsTensorIso_hom_tmul
    {R : Type u} [CommRing R] (S : Type u) [CommRing S] [Algebra R S]
    (M : ModuleCat.{max v u} R) (s : S) (m : M) :
    (PseudoCoherence.extendScalarsTensorIso (S := S) M).hom (s ⊗ₜ[R, algebraMap R S] m) =
      s ⊗ₜ[R] m := by
  -- `PseudoCoherence.extendScalarsTensorIso` is the identity transported along
  -- `(algebraMap R S).toAlgebra = ‹Algebra R S›`; rewriting the instance back makes the
  -- transport reflexivity.
  rw [← toAlgebra_algebraMap (R := R) (S := S)]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem exists_extendScalars_iso_localizedModuleFunctor
    {R : Type u} [CommRing R] (T : Submonoid R) :
    Nonempty (ModuleCat.extendScalars.{u, u, max v u} (algebraMap R (Localization T)) ≅
      ModuleCat.localizedModuleFunctor.{max v u} T) := by
  let S := Localization T
  let E (M : ModuleCat.{max v u} R) :=
    (IsLocalizedModule.isBaseChange T S (M.localizedModuleMkLinearMap T)).equiv
  refine ⟨NatIso.ofComponents
    (fun M => PseudoCoherence.extendScalarsTensorIso (S := S) M ≪≫ (E M).toModuleIso) ?_⟩
  intro M N f
  apply ModuleCat.ExtendScalars.hom_ext
  intro m
  change E N ((PseudoCoherence.extendScalarsTensorIso (S := S) N).hom
    (((ModuleCat.extendScalars (algebraMap R S)).map f).hom
      ((1 : S) ⊗ₜ[R, algebraMap R S] m))) =
    ((ModuleCat.localizedModuleFunctor T).map f).hom
      (E M ((PseudoCoherence.extendScalarsTensorIso (S := S) M).hom
        ((1 : S) ⊗ₜ[R, algebraMap R S] m)))
  rw [ModuleCat.ExtendScalars.map_tmul, extendScalarsTensorIso_hom_tmul,
    extendScalarsTensorIso_hom_tmul]
  simp only [E, IsBaseChange.equiv_tmul, one_smul]
  exact (IsLocalizedModule.map_apply T (M.localizedModuleMkLinearMap T)
    (N.localizedModuleMkLinearMap T) f.hom m).symm

end DCAG.Perfect
