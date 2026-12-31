/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/HigherDirectImage/FilteredColimits.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.CategoryTheory.Abelian.RightDerived
public import Mathlib.CategoryTheory.Sites.Hypercover.Zero
public import Preliminaries.CohomologyOnSites.HigherDirectImage.AbelianHigherDirectImageSheafification
public import Preliminaries.DerivedCategories.DerivedCategory.SheafSectionsRightDerived
import Mathlib.CategoryTheory.Sites.DenseSubsite.Basic
import Preliminaries.Tags.StacksAttribute

/-!
# Higher direct images and colimits of abelian sheaves

Let `u : D ⥤ C` be a continuous functor of sites, which defines a direct image `f_*`, and let
`(F_i)` be a diagram of abelian sheaves on `C` with a colimit. If every object of `D` has a covering
by objects `V` with `H^p(u(V), colim F_i) = colim H^p(u(V), F_i)`, then
`R^p f_* (colim F_i) = colim R^p f_* F_i`.

The sheaf `R^p f_* F` is associated to the presheaf `V ↦ H^p(u(V), F)`. So this follows from a
statement on presheaves: a cocone that is a colimit over the members of a covering of each object
becomes a colimit on the associated sheaves.

The equalities are formulated as `CategoryTheory.Limits.PreservesColimit`. No other colimit is
assumed to exist.

## Main results

* `DCAG.Cohomology.HigherDirectImage.isColimit_presheafToSheaf_mapCocone`: the statement on
  presheaves.
* `DCAG.Cohomology.HigherDirectImage.preservesColimit_rightDerived_sheafPushforwardContinuous`: the
  statement on higher direct images.

## References

* [Stacks Project, Tag 0H7B](https://stacks.math.columbia.edu/tag/0H7B)
* [Stacks Project, Tag 072W](https://stacks.math.columbia.edu/tag/072W)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open DCAG.Cohomology.SheafifiedHigherDirectImage

universe a a' b c d d'

namespace DCAG.Cohomology.HigherDirectImage

/-- Let `c` be a cocone of presheaves that is a colimit over the objects with a property `P`. If
every object has a covering by objects with `P`, then `c` becomes a colimit on the associated
sheaves. -/
theorem isColimit_presheafToSheaf_mapCocone {C A I : Type*} [Category* C] [Category* A]
    [Category* I] (K : GrothendieckTopology C) [HasSheafify K A] {F : I ⥤ Cᵒᵖ ⥤ A} (c : Cocone F)
    (P : ObjectProperty C) [P.ι.IsCoverDense K]
    (h : ∀ U, P U → Nonempty (IsColimit (((evaluation Cᵒᵖ A).obj (op U)).mapCocone c))) :
    Nonempty (IsColimit ((presheafToSheaf K A).mapCocone c)) := by
  let R := (Functor.whiskeringLeft _ _ A).obj P.ι.op
  have hR : IsColimit (R.mapCocone c) :=
    evaluationJointlyReflectsColimits _ fun U ↦ (h _ U.unop.property).some
  let e (P' : Cᵒᵖ ⥤ A) (Y : Sheaf K A) :
      ((presheafToSheaf K A).obj P' ⟶ Y) ≃ (R.obj P' ⟶ R.obj Y.obj) :=
    ((sheafificationAdjunction K A).homEquiv _ _).trans
      (Functor.IsCoverDense.restrictHomEquivHom (G := P.ι)).symm
  have he {P' P'' : Cᵒᵖ ⥤ A} (f : P' ⟶ P'') {Y : Sheaf K A}
      (g : (presheafToSheaf K A).obj P'' ⟶ Y) :
      e P' Y ((presheafToSheaf K A).map f ≫ g) = R.map f ≫ e P'' Y g :=
    congrArg (Functor.IsCoverDense.restrictHomEquivHom (G := P.ι)).symm
      ((sheafificationAdjunction K A).homEquiv_naturality_left f g)
  refine ⟨.ofExistsUnique fun s ↦ ?_⟩
  let t : Cocone (F ⋙ R) := ⟨R.obj s.pt.obj,
    { app i := e _ _ (s.ι.app i)
      naturality i j f := by
        simpa using (he (F.map f) (s.ι.app j)).symm.trans (congrArg (e _ _) (s.w f)) }⟩
  refine ⟨(e _ _).symm (hR.desc t), fun i ↦ (e _ _).injective ?_, fun m hm ↦ ?_⟩
  · exact (he _ _).trans (by simpa using hR.fac t i)
  · exact (e _ _).eq_symm_apply.2 (hR.uniq t _ fun i ↦
      (he (c.ι.app i) m).symm.trans (congrArg (e _ _) (hm i)))

/-- Let `u : D ⥤ C` be a continuous functor of sites and `F` a diagram of abelian sheaves on `C`. If
every object of `D` has a covering by objects over which the cohomology in degree `p` commutes with
the colimit of `F`, then `R^p f_*` commutes with this colimit. -/
theorem preservesColimit_rightDerived_sheafPushforwardContinuous'
    {C : Type a} {D : Type d} [Category.{a'} C] [Category.{d'} D]
    (J : GrothendieckTopology C) (K : GrothendieckTopology D)
    [HasSheafify J (Ab.{b})] [HasSheafify K (Ab.{b})]
    [EnoughInjectives (Sheaf J (Ab.{b}))]
    (u : D ⥤ C) [u.IsContinuous K J]
    (p : ℕ) {I : Type c} [SmallCategory I]
    (F : I ⥤ Sheaf J (Ab.{b}))
    (h : ∀ V : D, ∃ E : PreZeroHypercover.{d'} V, E.sieve₀ ∈ K V ∧
      ∀ i : E.I₀, PreservesColimit F
        (((sheafSections J (Ab.{b})).obj (op (u.obj (E.X i)))).rightDerived p)) :
    PreservesColimit F
      ((u.sheafPushforwardContinuous (Ab.{b}) K J).rightDerived p) := by
  let H := (pushforwardCohomologyPresheaf (K := J) (Ab.{b}) u).rightDerived p
  let P : ObjectProperty D := fun V ↦ PreservesColimit F
    (((sheafSections J (Ab.{b})).obj (op (u.obj V))).rightDerived p)
  have : P.ι.IsCoverDense K := ⟨fun V ↦ by
    obtain ⟨E, hE, hP⟩ := h V
    refine K.superset_covering ((Sieve.generate_le_iff _ _).2 ?_) hE
    rintro W g ⟨i⟩
    exact ⟨⟨⟨E.X i, hP i⟩, 𝟙 _, E.f i, Category.id_comp _⟩⟩⟩
  have : PreservesColimit F (H ⋙ presheafToSheaf K (Ab.{b})) := by
    refine ⟨fun {c} hc ↦ isColimit_presheafToSheaf_mapCocone K (H.mapCocone c) P fun V hV ↦ ?_⟩
    have : PreservesColimit F ((pushforwardCohomologyPresheaf (K := J) (Ab.{b}) u ⋙
        (evaluation Dᵒᵖ (Ab.{b})).obj (op V)).rightDerived p) := hV
    have := preservesColimit_of_natIso F
      (pushforwardCohomologyPresheafEvaluationIso (K := J) (Ab.{b}) u p V)
    exact ⟨isColimitOfPreserves (H ⋙ (evaluation Dᵒᵖ (Ab.{b})).obj (op V)) hc⟩
  exact preservesColimit_of_natIso F (rightDerivedPushforwardIso (Ab.{b}) u p).symm

/-- The statement of `preservesColimit_rightDerived_sheafPushforwardContinuous'` for small sites. -/
@[stacks 0H7B]
theorem preservesColimit_rightDerived_sheafPushforwardContinuous
    {C : Type a} {D : Type d} [SmallCategory C] [SmallCategory D]
    (J : GrothendieckTopology C) (K : GrothendieckTopology D)
    [HasSheafify J (Ab.{b})] [HasSheafify K (Ab.{b})]
    [EnoughInjectives (Sheaf J (Ab.{b}))]
    (u : D ⥤ C) [u.IsContinuous K J]
    (p : ℕ) {I : Type c} [SmallCategory I]
    (F : I ⥤ Sheaf J (Ab.{b}))
    (h : ∀ V : D, ∃ E : PreZeroHypercover.{d} V, E.sieve₀ ∈ K V ∧
      ∀ i : E.I₀, PreservesColimit F
        (((sheafSections J (Ab.{b})).obj (op (u.obj (E.X i)))).rightDerived p)) :
    PreservesColimit F
      ((u.sheafPushforwardContinuous (Ab.{b}) K J).rightDerived p) :=
  preservesColimit_rightDerived_sheafPushforwardContinuous' J K u p F h

end DCAG.Cohomology.HigherDirectImage

end
