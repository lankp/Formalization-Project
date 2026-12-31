/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ChowLemma/CoproductQuasiProjective.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; with
DisjointProjectiveEmbeddings.lean of the same folder; revised to the conventions of this library.
-/
module

public import Preliminaries.CommutativeAlgebra.Localization.Glueing.Functions
public import Preliminaries.SheavesOfModules.InvertiblePullbackFlat.SectionGenerator
public import Preliminaries.SheavesOfModules.PicardGroup.Descent
public import Preliminaries.SheavesOfModules.PicardGroup.Scheme
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjChain.ComplementaryLinearEmbeddings
public import SchemeTheory.Divisors.FiniteTrivialize.TargetCover
public import SchemeTheory.Divisors.NormAmple.Nonvanishing
public import SchemeTheory.Divisors.NormInvertible.Cocycle
public import SchemeTheory.MorphismsOfSchemes.CoproductImmersion
public import SchemeTheory.MorphismsOfSchemes.HProjective.Basic
public import SchemeTheory.MorphismsOfSchemes.QuasiProjective.Basic
public import SchemeTheory.MorphismsOfSchemes.QuasiProjective.SeparatedFiniteType
public import SchemeTheory.MorphismsOfSchemes.QuasiProjectiveCompactification.HProjective
public import SchemeTheory.PropertiesOfSchemes.SectionExtension.Multiplication
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Disjoint unions of projective and quasi-projective schemes

## Main results

* `AlgebraicGeometry.exists_disjoint_isClosedImmersion_projectiveSpaceOver`: closed immersions of
  `ℙⁿ_S` and `ℙᵐ_S` into `ℙ^{n+m+1}_S` with disjoint images.
* `AlgebraicGeometry.isProjectiveMorphism_coprodDesc`, `isHQuasiProjective_coprodDesc`: the disjoint
  union of two H-projective or H-quasi-projective schemes over `S` is again one.

## References

* [Stacks Project, Tag 01VW](https://stacks.math.columbia.edu/tag/01VW)
* [Stacks Project, Tag 089J](https://stacks.math.columbia.edu/tag/089J)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits DCAG.QuasiProjectiveCompactification
open DCAG.AlgebraicGeometry.RelativeProjChain

universe u

namespace AlgebraicGeometry

/-- Two morphisms to `Y` have disjoint images if they map to two morphisms to `W` with disjoint
images. -/
theorem disjoint_range_base_of_comp_eq {XA XB Y ZA ZB W : Scheme.{u}}
    {ma : XA ⟶ Y} {mb : XB ⟶ Y} {sA : XA ⟶ ZA} {sB : XB ⟶ ZB} {sY : Y ⟶ W}
    {i : ZA ⟶ W} {j : ZB ⟶ W} (ha : ma ≫ sY = sA ≫ i) (hb : mb ≫ sY = sB ≫ j)
    (hij : Disjoint (Set.range i.base) (Set.range j.base)) :
    Disjoint (Set.range ma.base) (Set.range mb.base) := by
  have key : ∀ {X Z : Scheme.{u}} {m : X ⟶ Y} {s : X ⟶ Z} {t : Z ⟶ W},
      m ≫ sY = s ≫ t → ∀ p, sY (m p) = t (s p) := fun h p ↦ by
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, h]
  rw [Set.disjoint_left] at hij ⊢
  rintro y ⟨pa, rfl⟩ ⟨pb, hpb⟩
  exact hij ⟨sA pa, (key ha pa).symm⟩ ⟨sB pb, by rw [← key hb pb, hpb]⟩

/-- The base change of a closed immersion along `S ⟶ Spec ℤ`. -/
private theorem isClosedImmersion_pullbackMap_terminal {S A B : Scheme.{u}} {i : A ⟶ B}
    (hi : IsClosedImmersion i) :
    ∃ f : pullback (terminal.from S) (terminal.from A) ⟶ pullback (terminal.from S)
        (terminal.from B),
      IsClosedImmersion f ∧ f ≫ pullback.fst _ _ = pullback.fst _ _ ∧
        f ≫ pullback.snd _ _ = pullback.snd _ _ ≫ i := by
  have : MorphismProperty.IsStableUnderComposition @IsClosedImmersion :=
    ⟨fun a c ha hc ↦ @IsClosedImmersion.comp _ _ _ a c ha hc⟩
  exact ⟨pullback.map _ _ _ _ (𝟙 S) i (𝟙 _) (by simp) (by simp),
    MorphismProperty.pullbackMap (P := @IsClosedImmersion) inferInstance hi
      (Category.id_comp _).symm (by simp),
    (pullback.lift_fst _ _ _).trans (Category.comp_id _), pullback.lift_snd _ _ _⟩

/-- There are closed immersions of `ℙⁿ_S` and `ℙᵐ_S` into `ℙ^{n+m+1}_S` with disjoint images. -/
theorem exists_disjoint_isClosedImmersion_projectiveSpaceOver (S : Scheme.{u}) (n m : ℕ) :
    ∃ (a : projectiveSpaceOver n S ⟶ projectiveSpaceOver (n + m + 1) S)
      (b : projectiveSpaceOver m S ⟶ projectiveSpaceOver (n + m + 1) S),
      IsClosedImmersion a ∧ IsClosedImmersion b ∧
        a ≫ (projectiveSpaceOver (n + m + 1) S ↘ S) = (projectiveSpaceOver n S ↘ S) ∧
        b ≫ (projectiveSpaceOver (n + m + 1) S ↘ S) = (projectiveSpaceOver m S ↘ S) ∧
        Disjoint (Set.range a.base) (Set.range b.base) := by
  obtain ⟨i, j, hi, hj, hij⟩ :=
    exists_disjoint_isClosedImmersion_projectiveSpaceAtUniverse.{u} n m
  obtain ⟨a, ha, haS, haY⟩ := isClosedImmersion_pullbackMap_terminal (S := S) hi
  obtain ⟨b, hb, hbS, hbY⟩ := isClosedImmersion_pullbackMap_terminal (S := S) hj
  exact ⟨a, b, ha, hb, haS, hbS, disjoint_range_base_of_comp_eq (sY := pullback.snd _ _)
    haY hbY hij⟩

/-- A morphism from a disjoint union composed with `h` is given by the two composites. -/
private theorem coprod_desc_comp_eq_desc {X Y Z S : Scheme.{u}} {a : X ⟶ Z} {b : Y ⟶ Z}
    {h : Z ⟶ S} {f : X ⟶ S} {g : Y ⟶ S} (ha : a ≫ h = f) (hb : b ≫ h = g) :
    coprod.desc a b ≫ h = coprod.desc f g := by
  rw [coprod.desc_comp, ha, hb]

/-- The disjoint union of two H-projective schemes over `S` is H-projective over `S`. -/
theorem isProjectiveMorphism_coprodDesc {X Y S : Scheme.{u}}
    {f : X ⟶ S} {g : Y ⟶ S}
    (hf : IsProjectiveMorphism f) (hg : IsProjectiveMorphism g) :
    IsProjectiveMorphism (coprod.desc f g) := by
  obtain ⟨n, i, hi, hif⟩ := hf
  obtain ⟨m, j, hj, hjg⟩ := hg
  obtain ⟨a, b, ha, hb, haS, hbS, hab⟩ :=
    exists_disjoint_isClosedImmersion_projectiveSpaceOver S n m
  have := hi
  have := hj
  have := ha
  have := hb
  have hdisj : Disjoint (Set.range (i ≫ a).base) (Set.range (j ≫ b).base) :=
    hab.mono (Set.range_comp_subset_range i a) (Set.range_comp_subset_range j b)
  refine ⟨n + m + 1, coprod.desc (i ≫ a) (j ≫ b),
    isClosedImmersion_coprodDesc (i ≫ a) (j ≫ b) hdisj,
    coprod_desc_comp_eq_desc (by rw [Category.assoc, haS, hif])
      (by rw [Category.assoc, hbS, hjg])⟩

/-- The disjoint union of two H-quasi-projective schemes over `S` is H-quasi-projective over
`S`. -/
@[ega "II 5.3.6" "special case"]
theorem isHQuasiProjective_coprodDesc {X Y S : Scheme.{u}}
    {f : X ⟶ S} {g : Y ⟶ S}
    (hf : IsHQuasiProjective f) (hg : IsHQuasiProjective g) :
    IsHQuasiProjective (coprod.desc f g) := by
  obtain ⟨X', jX, p, hjX, hp, hjXp⟩ :=
    exists_isOpenImmersion_isHProjective_of_isHQuasiProjective (f := f) hf
  obtain ⟨Y', jY, q, hjY, hq, hjYq⟩ :=
    exists_isOpenImmersion_isHProjective_of_isHQuasiProjective (f := g) hg
  have := hjX
  have := hjY
  have := hf.quasiCompact
  have := hg.quasiCompact
  have hdisj : Disjoint (Set.range (jX ≫ (coprod.inl : X' ⟶ X' ⨿ Y')).base)
      (Set.range (jY ≫ (coprod.inr : Y' ⟶ X' ⨿ Y')).base) := by
    rw [Set.disjoint_left]
    rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
    exact absurd hy (inr_ne_inl X' Y' (jX.base x) (jY.base y))
  refine isHQuasiProjective_of_exists_isOpenImmersion_isHProjective
    (quasiCompact_coprodDesc f g)
    ⟨X' ⨿ Y', coprod.desc (jX ≫ coprod.inl) (jY ≫ coprod.inr), coprod.desc p q,
      isOpenImmersion_coprodDesc (jX ≫ coprod.inl) (jY ≫ coprod.inr) hdisj,
      isProjectiveMorphism_coprodDesc hp hq,
      coprod_desc_comp_eq_desc (by rw [Category.assoc, coprod.inl_desc, hjXp])
        (by rw [Category.assoc, coprod.inr_desc, hjYq])⟩

end AlgebraicGeometry

end
