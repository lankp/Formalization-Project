/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/RightDerivedDelta.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Preliminaries.DerivedCategories.DerivedFunctorLongExact
public import Preliminaries.DerivedCategories.Resolution.NatHorseshoe

/-!
# The long exact sequence of right derived functors in the object variable

Let `Q : B ⥤ D` be an additive functor between abelian categories with `B` having enough
injectives, and let `0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0` be a short exact sequence of objects of `B`. There
is then a long exact sequence

  `0 ⟶ Q X₁ ⟶ Q X₂ ⟶ Q X₃ ⟶ R¹Q X₁ ⟶ ⋯ ⟶ RⁿQ X₁ ⟶ RⁿQ X₂ ⟶ RⁿQ X₃ ⟶ Rⁿ⁺¹Q X₁ ⟶ ⋯`

of right derived functors, in every degree.

Given a short exact sequence `0 ⟶ J₁ ⟶ J₂ ⟶ J₃ ⟶ 0` of cochain complexes, with `Jᵢ` an injective
resolution of `Xᵢ` and the two squares built from the augmentations commuting, applying `Q`
degreewise gives a short exact sequence of complexes in `D`. The connecting morphism is the
snake-lemma connecting morphism of that sequence, transported along
`CategoryTheory.InjectiveResolution.isoRightDerivedObj'`.

## Main definitions

* `DCAG.Cohomology.RightDerivedDelta.Horseshoe`: a resolution of a short exact sequence of
  objects by a short exact sequence of injective resolutions.
* `DCAG.Cohomology.RightDerivedDelta.Horseshoe.delta`: the connecting morphism
  `RⁿQ X₃ ⟶ Rⁿ⁺¹Q X₁`.

## Main results

* `DCAG.Cohomology.RightDerivedDelta.Horseshoe.exact_composableArrows₅`: the long exact
  sequence, as exactness of the six-term window
  `RⁿQ X₁ ⟶ RⁿQ X₂ ⟶ RⁿQ X₃ ⟶ Rⁿ⁺¹Q X₁ ⟶ Rⁿ⁺¹Q X₂ ⟶ Rⁿ⁺¹Q X₃` for every `n`.
* `DCAG.Cohomology.RightDerivedDelta.exists_delta_exact_composableArrows₅`: the long exact
  sequence of a short exact sequence, with no resolution mentioned.
* `DCAG.Cohomology.RightDerivedDelta.isZero_rightDerived_X₂`,
  `DCAG.Cohomology.RightDerivedDelta.isZero_rightDerived_X₃` and
  `DCAG.Cohomology.RightDerivedDelta.isZero_rightDerived_succ_X₁`: the three vanishing
  transfers read off the sequence, and
  `DCAG.Cohomology.RightDerivedDelta.nonempty_iso_rightDerived`, the isomorphism
  `RⁿQ X₃ ≅ Rⁿ⁺¹Q X₁` obtained when the two middle terms vanish.
* `DCAG.Cohomology.RightDerivedDelta.isIso_rightDerived_map_g`: `RⁿQ X₂ ⟶ RⁿQ X₃` is an
  isomorphism when `RⁿQ X₁` and `Rⁿ⁺¹Q X₁` vanish.

## References

* [Stacks Project, Tag 013T](https://stacks.math.columbia.edu/tag/013T)
* [Stacks Project, Tag 015B](https://stacks.math.columbia.edu/tag/015B)
* [Stacks Project, Tag 0111](https://stacks.math.columbia.edu/tag/0111)
-/

@[expose] public noncomputable section

open CategoryTheory Category Limits

universe v₁ v₂ u₁ u₂

namespace DCAG.Cohomology.RightDerivedDelta

variable {B : Type u₁} [Category.{v₁} B] [Abelian B]
  {D : Type u₂} [Category.{v₂} D] [Abelian D]

/-- A resolution of a short exact sequence `S` of objects by a short exact sequence of injective
resolutions: an injective resolution of each of the three terms of `S` together with a short exact
sequence of the three resolving complexes whose two squares, built from the augmentations,
commute. -/
structure Horseshoe (S : ShortComplex B) where
  /-- an injective resolution of the first term -/
  J₁ : InjectiveResolution S.X₁
  /-- an injective resolution of the middle term -/
  J₂ : InjectiveResolution S.X₂
  /-- an injective resolution of the last term -/
  J₃ : InjectiveResolution S.X₃
  /-- the first morphism of resolving complexes -/
  f : J₁.cocomplex ⟶ J₂.cocomplex
  /-- the second morphism of resolving complexes -/
  g : J₂.cocomplex ⟶ J₃.cocomplex
  /-- the two morphisms of resolving complexes compose to zero -/
  w : f ≫ g = 0
  /-- the sequence of resolving complexes is short exact -/
  shortExact : (ShortComplex.mk f g w).ShortExact
  /-- the square built from the first morphism and the augmentations commutes -/
  comm₁ : J₁.ι.f 0 ≫ f.f 0 = S.f ≫ J₂.ι.f 0
  /-- the square built from the second morphism and the augmentations commutes -/
  comm₂ : J₂.ι.f 0 ≫ g.f 0 = S.g ≫ J₃.ι.f 0

namespace Horseshoe

variable {S : ShortComplex B} (H : Horseshoe S) (Q : B ⥤ D) [Q.Additive]

/-- The image of the short exact sequence of resolving complexes under `Q`, applied degreewise. -/
@[reducible]
def mapSequence : ShortComplex (CochainComplex D ℕ) :=
  ShortComplex.mk ((Q.mapHomologicalComplex (ComplexShape.up ℕ)).map H.f)
    ((Q.mapHomologicalComplex (ComplexShape.up ℕ)).map H.g)
    (by rw [← Functor.map_comp, H.w, Functor.map_zero])

/-- Applying an additive functor `Q` degreewise to the resolution of a short exact sequence
leaves it short exact. -/
theorem shortExact_mapSequence : (H.mapSequence Q).ShortExact := by
  refine HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n ↦ ?_
  have hn := (HomologicalComplex.shortExact_iff_degreewise_shortExact
    (ShortComplex.mk H.f H.g H.w)).1 H.shortExact n
  have hinj : Injective ((ShortComplex.mk H.f H.g H.w).map
      (HomologicalComplex.eval B (ComplexShape.up ℕ) n)).X₁ := H.J₁.injective n
  exact (hn.splittingOfInjective.map Q).shortExact

variable [HasInjectiveResolutions B]

/-- The connecting morphism `RⁿQ X₃ ⟶ Rⁿ⁺¹Q X₁` of a short exact sequence
`0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0`, computed from a resolution of that sequence: the snake-lemma
connecting morphism of the short exact sequence of complexes obtained by applying `Q` degreewise
to the resolving complexes, read through the identification of the homology of those complexes
with the right derived functors. -/
def delta (n : ℕ) : (Q.rightDerived n).obj S.X₃ ⟶ (Q.rightDerived (n + 1)).obj S.X₁ :=
  (H.J₃.isoRightDerivedObj' Q n).hom ≫
    (H.shortExact_mapSequence Q).δ n (n + 1) (ComplexShape.up_rel_succ n) ≫
      (H.J₁.isoRightDerivedObj' Q (n + 1)).inv

/-- `RⁿQ` applied to the first morphism of `S`, computed on the resolution. -/
theorem rightDerived_map_f (n : ℕ) :
    (Q.rightDerived n).map S.f = (H.J₁.isoRightDerivedObj' Q n).hom ≫
      HomologicalComplex.homologyMap
          ((Q.mapHomologicalComplex (ComplexShape.up ℕ)).map H.f) n ≫
        (H.J₂.isoRightDerivedObj' Q n).inv := by
  rw [← assoc, Iso.eq_comp_inv]
  exact InjectiveResolution.isoRightDerivedObj_hom_naturality S.f H.J₁ H.J₂ H.f H.comm₁ Q n

/-- `RⁿQ` applied to the second morphism of `S`, computed on the resolution. -/
theorem rightDerived_map_g (n : ℕ) :
    (Q.rightDerived n).map S.g = (H.J₂.isoRightDerivedObj' Q n).hom ≫
      HomologicalComplex.homologyMap
          ((Q.mapHomologicalComplex (ComplexShape.up ℕ)).map H.g) n ≫
        (H.J₃.isoRightDerivedObj' Q n).inv := by
  rw [← assoc, Iso.eq_comp_inv]
  exact InjectiveResolution.isoRightDerivedObj_hom_naturality S.g H.J₂ H.J₃ H.g H.comm₂ Q n

/-- The long exact sequence of the right derived functors of a fixed additive functor, in the
object variable: for a short exact sequence `0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0` of objects of `B`, the
six-term window

  `RⁿQ X₁ ⟶ RⁿQ X₂ ⟶ RⁿQ X₃ ⟶ Rⁿ⁺¹Q X₁ ⟶ Rⁿ⁺¹Q X₂ ⟶ Rⁿ⁺¹Q X₃`

is exact, with `DCAG.Cohomology.RightDerivedDelta.Horseshoe.delta` as the connecting morphism.
-/
theorem exact_composableArrows₅ (n : ℕ) :
    (ComposableArrows.mk₅ ((Q.rightDerived n).map S.f) ((Q.rightDerived n).map S.g)
      (H.delta Q n) ((Q.rightDerived (n + 1)).map S.f)
      ((Q.rightDerived (n + 1)).map S.g)).Exact :=
  ComposableArrows.exact_of_iso
    (ComposableArrows.isoMk₅
      (H.J₁.isoRightDerivedObj' Q n).symm (H.J₂.isoRightDerivedObj' Q n).symm
      (H.J₃.isoRightDerivedObj' Q n).symm (H.J₁.isoRightDerivedObj' Q (n + 1)).symm
      (H.J₂.isoRightDerivedObj' Q (n + 1)).symm (H.J₃.isoRightDerivedObj' Q (n + 1)).symm
      (InjectiveResolution.isoRightDerivedObj_inv_naturality S.f H.J₁ H.J₂ H.f H.comm₁ Q n).symm
      (InjectiveResolution.isoRightDerivedObj_inv_naturality S.g H.J₂ H.J₃ H.g H.comm₂ Q n).symm
      (Iso.inv_hom_id_assoc (H.J₃.isoRightDerivedObj' Q n) _).symm
      (InjectiveResolution.isoRightDerivedObj_inv_naturality S.f H.J₁ H.J₂ H.f H.comm₁ Q
        (n + 1)).symm
      (InjectiveResolution.isoRightDerivedObj_inv_naturality S.g H.J₂ H.J₃ H.g H.comm₂ Q
        (n + 1)).symm)
    (HomologicalComplex.HomologySequence.composableArrows₅_exact
      (H.shortExact_mapSequence Q) n (n + 1) (ComplexShape.up_rel_succ n))

include H in
/-- The morphism `R⁰Q X₁ ⟶ R⁰Q X₂` is a monomorphism. -/
theorem mono_rightDerived_zero_map_f : Mono ((Q.rightDerived 0).map S.f) := by
  have hmono : Mono ((H.mapSequence Q).f.f 0) :=
    ((HomologicalComplex.shortExact_iff_degreewise_shortExact _).1
      (H.shortExact_mapSequence Q) 0).mono_f
  have h1 : Mono (HomologicalComplex.homologyMap (H.mapSequence Q).f 0 ≫
      (CochainComplex.isoHomologyπ₀ (H.mapSequence Q).X₂).inv) := by
    rw [CochainComplex.isoHomologyπ₀_inv_naturality]
    infer_instance
  have h2 : Mono (HomologicalComplex.homologyMap (H.mapSequence Q).f 0) :=
    mono_of_mono (HomologicalComplex.homologyMap (H.mapSequence Q).f 0)
      (CochainComplex.isoHomologyπ₀ (H.mapSequence Q).X₂).inv
  rw [H.rightDerived_map_f Q 0]
  infer_instance

/-- The connecting morphism is a monomorphism when `RⁿQ X₂` vanishes. -/
theorem mono_delta (n : ℕ) (h : IsZero ((Q.rightDerived n).obj S.X₂)) : Mono (H.delta Q n) := by
  have := (H.shortExact_mapSequence Q).mono_δ n (n + 1) (ComplexShape.up_rel_succ n)
    (h.of_iso (H.J₂.isoRightDerivedObj' Q n).symm)
  dsimp only [delta]
  infer_instance

/-- The connecting morphism is an epimorphism when `Rⁿ⁺¹Q X₂` vanishes. -/
theorem epi_delta (n : ℕ) (h : IsZero ((Q.rightDerived (n + 1)).obj S.X₂)) :
    Epi (H.delta Q n) := by
  have := (H.shortExact_mapSequence Q).epi_δ n (n + 1) (ComplexShape.up_rel_succ n)
    (h.of_iso (H.J₂.isoRightDerivedObj' Q (n + 1)).symm)
  dsimp only [delta]
  infer_instance

/-- The connecting morphism `RⁿQ X₃ ⟶ Rⁿ⁺¹Q X₁` is an isomorphism when `RⁿQ X₂` and
`Rⁿ⁺¹Q X₂` vanish. -/
theorem isIso_delta (n : ℕ) (h : IsZero ((Q.rightDerived n).obj S.X₂))
    (h' : IsZero ((Q.rightDerived (n + 1)).obj S.X₂)) : IsIso (H.delta Q n) :=
  have := H.mono_delta Q n h
  have := H.epi_delta Q n h'
  isIso_of_mono_of_epi _

include H in
/-- `RⁿQ X₂ ⟶ RⁿQ X₃` is an isomorphism when `RⁿQ X₁` and `Rⁿ⁺¹Q X₁` both vanish. -/
theorem isIso_rightDerived_map_g (n : ℕ) (h : IsZero ((Q.rightDerived n).obj S.X₁))
    (h' : IsZero ((Q.rightDerived (n + 1)).obj S.X₁)) :
    IsIso ((Q.rightDerived n).map S.g) := by
  have hse := H.shortExact_mapSequence Q
  have hmono : Mono (HomologicalComplex.homologyMap (H.mapSequence Q).g n) :=
    (ShortComplex.exact_iff_mono _
      ((h.of_iso (H.J₁.isoRightDerivedObj' Q n).symm).eq_of_src _ 0)).1 (hse.homology_exact₂ n)
  have hepi : Epi (HomologicalComplex.homologyMap (H.mapSequence Q).g n) :=
    (ShortComplex.exact_iff_epi _
      ((h'.of_iso (H.J₁.isoRightDerivedObj' Q (n + 1)).symm).eq_of_tgt _ 0)).1
      (hse.homology_exact₃ n (n + 1) (ComplexShape.up_rel_succ n))
  have := isIso_of_mono_of_epi (HomologicalComplex.homologyMap (H.mapSequence Q).g n)
  rw [H.rightDerived_map_g Q n]
  infer_instance

end Horseshoe

section Vanishing

variable {T : ShortComplex D}

/-- Transfer of vanishing along an exact short complex: if the outer terms of `T` are isomorphic to
zero objects, so is the middle term. -/
private theorem isZero_of_exact_of_iso (hT : T.Exact) {A₁ A₂ A₃ : D} (e₁ : A₁ ≅ T.X₁)
    (e₂ : A₂ ≅ T.X₂) (e₃ : A₃ ≅ T.X₃) (h₁ : IsZero A₁) (h₃ : IsZero A₃) : IsZero A₂ := by
  have hm : Mono T.g := (T.exact_iff_mono ((h₁.of_iso e₁.symm).eq_of_src T.f 0)).1 hT
  refine IsZero.of_iso ?_ e₂
  rw [IsZero.iff_id_eq_zero, ← cancel_mono T.g, id_comp, zero_comp]
  exact (h₃.of_iso e₃.symm).eq_of_tgt _ _

end Vanishing

namespace Horseshoe

variable {S : ShortComplex B} (H : Horseshoe S) (Q : B ⥤ D) [Q.Additive]
  [HasInjectiveResolutions B]

include H in
/-- `RⁿQ X₂` vanishes when `RⁿQ X₁` and `RⁿQ X₃` do. -/
theorem isZero_rightDerived_X₂ (n : ℕ) (h₁ : IsZero ((Q.rightDerived n).obj S.X₁))
    (h₃ : IsZero ((Q.rightDerived n).obj S.X₃)) : IsZero ((Q.rightDerived n).obj S.X₂) :=
  isZero_of_exact_of_iso ((H.shortExact_mapSequence Q).homology_exact₂ n)
    (H.J₁.isoRightDerivedObj' Q n) (H.J₂.isoRightDerivedObj' Q n)
    (H.J₃.isoRightDerivedObj' Q n) h₁ h₃

end Horseshoe

section Existence

variable [EnoughInjectives B] {S : ShortComplex B} (hS : S.ShortExact) (Q : B ⥤ D) [Q.Additive]

/-- A resolution of a short exact sequence of objects by a short exact sequence of injective
resolutions, chosen by the horseshoe lemma. -/
noncomputable def horseshoe : Horseshoe S :=
  Classical.choice (by
    obtain ⟨J₁, J₂, J₃, f, g, w, hse, h₁, h₂, -⟩ := hS.exists_injectiveResolution_shortExact
    exact ⟨⟨J₁, J₂, J₃, f, g, w, hse, h₁, h₂⟩⟩)

include hS in
/-- The long exact sequence of the right derived functors of a fixed additive functor, in the
object variable: for a short exact sequence
`0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0` of objects of an abelian category with enough injectives and an additive
`Q`, there are connecting morphisms `δⁿ : RⁿQ X₃ ⟶ Rⁿ⁺¹Q X₁` such that `R⁰Q X₁ ⟶ R⁰Q X₂` is a
monomorphism and

  `RⁿQ X₁ ⟶ RⁿQ X₂ ⟶ RⁿQ X₃ ⟶ Rⁿ⁺¹Q X₁ ⟶ Rⁿ⁺¹Q X₂ ⟶ Rⁿ⁺¹Q X₃`

is exact for every `n`. -/
theorem exists_delta_exact_composableArrows₅ :
    ∃ delta : ∀ n : ℕ, (Q.rightDerived n).obj S.X₃ ⟶ (Q.rightDerived (n + 1)).obj S.X₁,
      Mono ((Q.rightDerived 0).map S.f) ∧
        ∀ n : ℕ, (ComposableArrows.mk₅ ((Q.rightDerived n).map S.f)
          ((Q.rightDerived n).map S.g) (delta n) ((Q.rightDerived (n + 1)).map S.f)
          ((Q.rightDerived (n + 1)).map S.g)).Exact :=
  ⟨(horseshoe hS).delta Q, (horseshoe hS).mono_rightDerived_zero_map_f Q,
    (horseshoe hS).exact_composableArrows₅ Q⟩

include hS in
/-- `RⁿQ X₂` vanishes when `RⁿQ X₁` and `RⁿQ X₃` do. -/
theorem isZero_rightDerived_X₂ (n : ℕ) (h₁ : IsZero ((Q.rightDerived n).obj S.X₁))
    (h₃ : IsZero ((Q.rightDerived n).obj S.X₃)) : IsZero ((Q.rightDerived n).obj S.X₂) :=
  (horseshoe hS).isZero_rightDerived_X₂ Q n h₁ h₃

include hS in
/-- `RⁿQ X₃ ≅ Rⁿ⁺¹Q X₁` when the two middle terms `RⁿQ X₂` and `Rⁿ⁺¹Q X₂` vanish. -/
theorem nonempty_iso_rightDerived (n : ℕ) (h : IsZero ((Q.rightDerived n).obj S.X₂))
    (h' : IsZero ((Q.rightDerived (n + 1)).obj S.X₂)) :
    Nonempty ((Q.rightDerived n).obj S.X₃ ≅ (Q.rightDerived (n + 1)).obj S.X₁) :=
  ⟨@asIso _ _ _ _ ((horseshoe hS).delta Q n) ((horseshoe hS).isIso_delta Q n h h')⟩

include hS in
/-- `RⁿQ X₂ ⟶ RⁿQ X₃` is an isomorphism when `RⁿQ X₁` and `Rⁿ⁺¹Q X₁` both vanish. -/
theorem isIso_rightDerived_map_g (n : ℕ) (h : IsZero ((Q.rightDerived n).obj S.X₁))
    (h' : IsZero ((Q.rightDerived (n + 1)).obj S.X₁)) :
    IsIso ((Q.rightDerived n).map S.g) :=
  (horseshoe hS).isIso_rightDerived_map_g Q n h h'

end Existence

end DCAG.Cohomology.RightDerivedDelta

end
