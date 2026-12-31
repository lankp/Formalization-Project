/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/QuasiCompact/CoveringSetFromCoversTop.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.CategoryTheory.Sites.CoversTop.Basic
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Preliminaries.SitesAndSheaves.QuasiCompact.ObjectsAndColimits
public import Preliminaries.SitesAndSheaves.QuasiCompact.SheafifiedYoneda

/-!
# Coverings of a site as surjections of sheaves of sets

For an object `U` of a site let `h_U^#` be the sheaf associated to the presheaf that `U` represents.
Coverings of the site give surjections of these sheaves. This serves to verify the conditions of
`CategoryTheory.Sheaf.exists_set_isLocallySurjective_and_isQuasiCompact_prod_self`.

## Main results

* `CategoryTheory.Sheaf.isLocallySurjective_terminal_from_sigma_sheafifiedYoneda`: if the `U i`
  cover the final object, then `∐ h_{U i}^# ⟶ *` is a surjection.
* `CategoryTheory.Sheaf.isLocallySurjective_sigmaDesc_prodLift_of_mem`: if `W ⟶ U ⨯ U'` is a
  covering, then `h_W^# ⟶ h_U^# ⨯ h_{U'}^#` is a surjection.
* `CategoryTheory.Sheaf.preservesFiniteLimits_sheafifiedYoneda`: the functor `U ↦ h_U^#` preserves
  finite limits.

## References

* [Stacks Project, Tag 0GMS](https://stacks.math.columbia.edu/tag/0GMS)
* [Stacks Project, Tag 0GMR](https://stacks.math.columbia.edu/tag/0GMR)
* [Stacks Project, Tag 00WT](https://stacks.math.columbia.edu/tag/00WT)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

namespace CategoryTheory

namespace Sheaf

universe v u

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)

/-- The coproduct of the sheaves `h_{U i}^#` exists. The instance is stated because the search for
it is long. -/
noncomputable instance hasColimit_discrete_sheafifiedYoneda {ι : Type max u v} (U : ι → C) :
    HasColimit (Discrete.functor fun i ↦ (sheafifiedYoneda J).obj (U i)) := inferInstance

/-- The final sheaf of sets has at most one section over every object. -/
theorem subsingleton_terminalSheaf_obj (V : C) :
    Subsingleton ((⊤_ (Sheaf J (Type max u v))).obj.obj (op V)) :=
  have : Subsingleton ((sheafifiedYoneda J).obj V ⟶ ⊤_ (Sheaf J (Type max u v))) :=
    ⟨fun f g ↦ terminal.hom_ext f g⟩
  (sectionEquiv J (X := V) (F := ⊤_ (Sheaf J (Type max u v)))).symm.subsingleton

/-- If the family `U` covers the final object, then `∐ h_{U i}^# ⟶ *` is a surjection of sheaves of
sets. -/
theorem isLocallySurjective_terminal_from_sigma_sheafifiedYoneda {ι : Type max u v} (U : ι → C)
    (hU : J.CoversTop U) :
    IsLocallySurjective (terminal.from (∐ fun i ↦ (sheafifiedYoneda J).obj (U i))) := by
  refine ⟨fun {W} _ ↦ J.superset_covering (fun V g hg ↦ ?_) (hU W)⟩
  obtain ⟨i, ⟨b⟩⟩ := (Sieve.mem_ofObjects_iff U g).1 hg
  exact ⟨sectionEquiv J ((sheafifiedYoneda J).map b ≫
      Sigma.ι (fun i ↦ (sheafifiedYoneda J).obj (U i)) i),
    (subsingleton_terminalSheaf_obj J V).elim _ _⟩

/-- The functor `U ↦ h_U^#` preserves finite limits. -/
theorem preservesFiniteLimits_sheafifiedYoneda :
    PreservesFiniteLimits (sheafifiedYoneda J) :=
  have _ : PreservesFiniteLimits (uliftYoneda.{u, v, u} (C := C)) := inferInstance
  have _ : PreservesFiniteLimits (presheafToSheaf J (Type max u v)) := inferInstance
  comp_preservesFiniteLimits _ _

variable [HasBinaryProducts C]

/-- The morphism `h_{U ⨯ U'}^# ⟶ h_U^# ⨯ h_{U'}^#` is an isomorphism. -/
theorem isIso_prodComparison_sheafifiedYoneda (U U' : C) :
    IsIso (prodComparison (sheafifiedYoneda J) U U') :=
  have _ := preservesFiniteLimits_sheafifiedYoneda J
  have _ : PreservesLimit (pair U U') (sheafifiedYoneda J) := inferInstance
  inferInstance

/-- If `p : W ⟶ U ⨯ U'` generates a covering sieve, then `h_W^# ⟶ h_U^# ⨯ h_{U'}^#` is a surjection
of sheaves of sets. -/
theorem isLocallySurjective_sigmaDesc_prodLift_of_mem {ι : Type max u v}
    {U U' W : C} (p : W ⟶ U ⨯ U')
    (hp : Sieve.ofArrows (fun _ : ι ↦ W) (fun _ ↦ p) ∈ J (U ⨯ U')) :
    IsLocallySurjective (Sigma.desc fun _ : ι ↦
      prod.lift ((sheafifiedYoneda J).map (p ≫ prod.fst))
        ((sheafifiedYoneda J).map (p ≫ prod.snd))) := by
  have hfac : (Sigma.desc fun _ : ι ↦ (sheafifiedYoneda J).map p) ≫
      prodComparison (sheafifiedYoneda J) U U' =
      Sigma.desc fun _ : ι ↦
        prod.lift ((sheafifiedYoneda J).map (p ≫ prod.fst))
          ((sheafifiedYoneda J).map (p ≫ prod.snd)) := by
    refine Sigma.hom_ext _ _ fun i ↦ ?_
    rw [← Category.assoc, Sigma.ι_comp_desc, Sigma.ι_comp_desc, prodComparison, prod.comp_lift,
      ← Functor.map_comp, ← Functor.map_comp]
  have _ : IsLocallySurjective (Sigma.desc fun _ : ι ↦ (sheafifiedYoneda J).map p) :=
    (DCAG.Sites.QuasiCompactCriterion.isLocallySurjective_sigmaDesc_sheafifiedYoneda_map_iff
      (J := J) (fun _ : ι ↦ p)).2 hp
  have _ := isIso_prodComparison_sheafifiedYoneda J U U'
  exact hfac ▸ inferInstance

end Sheaf

end CategoryTheory
