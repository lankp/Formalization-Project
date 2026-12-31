/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/HomComplex/ProjectiveRHom.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Preliminaries.HomologicalAlgebra.DoubleComplex.Pages
public import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
public import Preliminaries.DerivedCategories.DerivedCategory.DerivedLimits
public import Preliminaries.DerivedCategories.DerivedCategory.HomToInjectiveSingle
public import Preliminaries.MoreOnAlgebra.HomComplex.DerivedAdjunction

/-!
# `RHom` out of a bounded above complex of projective modules

`R` is a commutative ring.  For a bounded above complex `P` of projective `R`-modules and any
complex `L`, the Hom complex `Hom^•(P, L)` represents `RHom(P, L)`.

## Main definitions

* `DCAG.DerivedHom.ProjectiveHomComparison`: isomorphisms `RHom(P, L) ≅ Hom^•(P, L)`, natural in `P`
  and `L`, that are the comparison of the derived tensor-Hom adjunction for K-injective `L`.
* `DCAG.DerivedHom.projectiveHomComparison`: the comparison, through a K-injective resolution
  of `L`.
* `DCAG.DerivedHom.projectiveHomComparisonULift`: the same with a free universe for the modules.

## Main results

* `DCAG.DerivedHom.postcomp_quasiIso_of_isKProjective`: `Hom^•(P, -)` preserves quasi-isomorphisms
  for `P` K-projective.
* `DCAG.DerivedHom.ProjectiveHomComparison.resolution_comparison`: the comparison and a map to a
  K-injective complex.

## References

* [Stacks: Tag 0A63](https://stacks.math.columbia.edu/tag/0A63)
* [Stacks: Tag 0A66](https://stacks.math.columbia.edu/tag/0A66)
-/

@[expose] public noncomputable section

open CategoryTheory

universe v u w

namespace DCAG.DerivedHom

/-- The natural comparison with the `R`-linear Hom complex for bounded-above projective
sources. The derived-Hom bifunctor is the fixed construction of 0A63, not extra data supplied
as a hypothesis. The target complex has no boundedness, flatness, or injectivity hypothesis. -/
structure ProjectiveHomComparison (R : Type u) [CommRing R]
    [HasDerivedCategory.{w} (ModuleCat.{u} R)] where
  /-- The Hom complex represents the derived internal Hom. -/
  iso (P L : CochainComplex (ModuleCat.{u} R) ℤ) (d : ℤ) [P.IsStrictlyLE d]
      [∀ i, Projective (P.X i)] :
    (derivedHomAdjunction (R := R)).hom.obj
        (Opposite.op (DerivedCategory.Q.obj P), DerivedCategory.Q.obj L) ≅
      DerivedCategory.Q.obj (CochainComplex.HomComplexR R P L)
  /-- Contravariant naturality in the projective source and covariant naturality in the
  arbitrary target, for the actual functorial maps of Hom complexes. -/
  naturality (P P' L L' : CochainComplex (ModuleCat.{u} R) ℤ) (d d' : ℤ)
      [P.IsStrictlyLE d] [P'.IsStrictlyLE d']
      [∀ i, Projective (P.X i)] [∀ i, Projective (P'.X i)]
      (f : P' ⟶ P) (g : L ⟶ L') :
    (derivedHomAdjunction (R := R)).hom.map
          ((DerivedCategory.Q.map f).op, DerivedCategory.Q.map g) ≫
        (iso P' L' d').hom =
      (iso P L d).hom ≫ DerivedCategory.Q.map (DCAG.HomComplex.TensorHomMap.map P P' L
        L' f g)
  /-- On a K-injective target this is the defining comparison of 0A63. -/
  iso_eq_homIso (P I : CochainComplex (ModuleCat.{u} R) ℤ) (d : ℤ)
      [P.IsStrictlyLE d] [∀ i, Projective (P.X i)] [I.IsKInjective] :
    iso P I d = (derivedHomAdjunction (R := R)).homIso P I

namespace ProjectiveHomComparison

variable {R : Type u} [CommRing R] [HasDerivedCategory.{w} (ModuleCat.{u} R)]

/-- The comparison square used in the source proof, for a map to a K-injective target.
In particular it applies to every K-injective resolution of the arbitrary target complex. -/
theorem resolution_comparison (e : ProjectiveHomComparison R)
    (P L I : CochainComplex (ModuleCat.{u} R) ℤ) (d : ℤ)
    [P.IsStrictlyLE d] [∀ i, Projective (P.X i)] [I.IsKInjective] (f : L ⟶ I) :
    (e.iso P L d).hom ≫
        DerivedCategory.Q.map (DCAG.HomComplex.TensorHomMap.map P P L I (𝟙 P) f) =
      (derivedHomAdjunction (R := R)).hom.map
          (𝟙 (Opposite.op (DerivedCategory.Q.obj P)), DerivedCategory.Q.map f) ≫
        ((derivedHomAdjunction (R := R)).homIso P I).hom := by
  simpa only [e.iso_eq_homIso, DerivedCategory.Q.map_id P, op_id] using
    (e.naturality P P L I d d (𝟙 P) f).symm

end ProjectiveHomComparison

open CochainComplex HomComplex DCAG.HomComplex.TensorHomMap

/-- `Hom^•(P, -)` preserves quasi-isomorphisms for `P` K-projective. -/
lemma postcomp_quasiIso_of_isKProjective {R : Type u} [CommRing R]
    {P L L' : CochainComplex (ModuleCat.{u} R) ℤ} [P.IsKProjective] (f : L ⟶ L') [QuasiIso f] :
    QuasiIso (postcomp R P L L' f) := by
  rw [DCAG.DerivedHom.Construction.homComplex_quasiIso_iff]
  intro n
  apply (Function.Bijective.of_comp_iff' (CohomologyClass.toHom_bijective P L' n) _).1
  have hP := IsKProjective.leftOrthogonal P
  rw [← ObjectProperty.isColocal_trW] at hP
  have hf : HomotopyCategory.quasiIso (ModuleCat R) (.up ℤ)
      ((HomotopyCategory.quotient _ _).map (f⟦n⟧')) := by
    rw [HomotopyCategory.quotient_map_mem_quasiIso_iff]
    exact (inferInstance : QuasiIso (f⟦n⟧'))
  rw [HomotopyCategory.quasiIso_eq_trW_subcategoryAcyclic] at hf
  simpa only [Function.comp_def,
    DCAG.DerivedHom.Construction.homClassesMap_postcomp_toHom] using
    (hP _ hf).comp (CohomologyClass.toHom_bijective P L n)

section Comparison

variable {R : Type u} [CommRing R] [HasDerivedCategory.{w} (ModuleCat.{u} R)]

/-- For `P` K-projective, `Hom^•(P, f)` depends in the derived category only on the image
of `f`. -/
private lemma Q_postcomp_eq (P : CochainComplex (ModuleCat.{u} R) ℤ) [P.IsKProjective]
    {L L' : CochainComplex (ModuleCat.{u} R) ℤ} (f g : L ⟶ L')
    (h : DerivedCategory.Q.map f = DerivedCategory.Q.map g) :
    DerivedCategory.Q.map (postcomp R P L L' f) = DerivedCategory.Q.map (postcomp R P L L' g) := by
  let F : CochainComplex (ModuleCat.{u} R) ℤ ⥤ DerivedCategory (ModuleCat.{u} R) :=
    MonoidalClosed.homComplexFunctor P ⋙ DerivedCategory.Q
  have hF : (HomologicalComplex.quasiIso (ModuleCat R) (.up ℤ)).IsInvertedBy F := fun _ _ g hg ↦
    have : QuasiIso g := hg
    (DerivedCategory.isIso_Q_map_iff_quasiIso (ModuleCat R) _).2
      (postcomp_quasiIso_of_isKProjective g)
  let e := Localization.fac F hF DerivedCategory.Q
  change F.map f = F.map g
  rw [← cancel_epi (e.hom.app L), ← e.hom.naturality f, ← e.hom.naturality g]
  exact congr((Localization.lift F hF DerivedCategory.Q).map $h ≫ _)

private instance (P : CochainComplex (ModuleCat.{u} R) ℤ) [P.IsKProjective]
    {L L' : CochainComplex (ModuleCat.{u} R) ℤ} (f : L ⟶ L') [QuasiIso f] :
    IsIso (DerivedCategory.Q.map (postcomp R P L L' f)) :=
  (DerivedCategory.isIso_Q_map_iff_quasiIso (ModuleCat R) _).2
    (postcomp_quasiIso_of_isKProjective f)

/-- The K-injective resolution through which the comparison is defined. -/
private def resolution (L : CochainComplex (ModuleCat.{u} R) ℤ) :
    CochainComplex (ModuleCat.{u} R) ℤ :=
  (exists_quasiIso_isKInjective L).choose

private def ι (L : CochainComplex (ModuleCat.{u} R) ℤ) : L ⟶ resolution L :=
  (exists_quasiIso_isKInjective L).choose_spec.choose

private instance (L : CochainComplex (ModuleCat.{u} R) ℤ) : QuasiIso (ι L) :=
  (exists_quasiIso_isKInjective L).choose_spec.choose_spec.1

private instance (L : CochainComplex (ModuleCat.{u} R) ℤ) : (resolution L).IsKInjective :=
  (exists_quasiIso_isKInjective L).choose_spec.choose_spec.2

private def comparisonIso (P L : CochainComplex (ModuleCat.{u} R) ℤ) [P.IsKProjective] :
    (derivedHomAdjunction (R := R)).hom.obj
        (Opposite.op (DerivedCategory.Q.obj P), DerivedCategory.Q.obj L) ≅
      DerivedCategory.Q.obj (HomComplexR R P L) :=
  (derivedHomAdjunction (R := R)).hom.mapIso
      (Iso.prod (Iso.refl _) (asIso (DerivedCategory.Q.map (ι L)))) ≪≫
    (derivedHomAdjunction (R := R)).homIso P (resolution L) ≪≫
    (asIso (DerivedCategory.Q.map (postcomp R P L (resolution L) (ι L)))).symm

private lemma comparisonIso_hom_postcomp (P L : CochainComplex (ModuleCat.{u} R) ℤ)
    [P.IsKProjective] :
    (comparisonIso P L).hom ≫ DerivedCategory.Q.map (postcomp R P L (resolution L) (ι L)) =
      (derivedHomAdjunction (R := R)).hom.map
          (𝟙 (Opposite.op (DerivedCategory.Q.obj P)), DerivedCategory.Q.map (ι L)) ≫
        ((derivedHomAdjunction (R := R)).homIso P (resolution L)).hom := by
  simp [comparisonIso]

private lemma comparisonIso_eq_homIso (P I : CochainComplex (ModuleCat.{u} R) ℤ)
    [P.IsKProjective] [I.IsKInjective] :
    comparisonIso P I = (derivedHomAdjunction (R := R)).homIso P I := by
  apply Iso.ext
  rw [← cancel_mono (DerivedCategory.Q.map (postcomp R P I (resolution I) (ι I))),
    comparisonIso_hom_postcomp]
  have := (derivedHomAdjunction (R := R)).homIso_naturality (𝟙 P) (ι I)
  rwa [precomp_id, Category.id_comp, DerivedCategory.Q.map_id, op_id] at this

private theorem comparisonIso_naturality_aux {R : Type u} [CommRing R]
    [HasDerivedCategory (ModuleCat R)] {P P' L L' : CochainComplex (ModuleCat.{u} R) ℤ}
    [P.IsKProjective] [P'.IsKProjective] {f : P' ⟶ P} {g : L ⟶ L'}
    {k : resolution L ⟶ resolution L'}
    (hsq : DerivedCategory.Q.map (ι L ≫ k) = DerivedCategory.Q.map (g ≫ ι L'))
    (hc : precomp R P' P L f ≫ postcomp R P' L (resolution L') (ι L ≫ k) =
      postcomp R P L (resolution L) (ι L) ≫
        precomp R P' P (resolution L) f ≫ postcomp R P' (resolution L) (resolution L') k) :
    let A (L : CochainComplex (ModuleCat.{u} R) ℤ) :=
      (Opposite.op (DerivedCategory.Q.obj P), DerivedCategory.Q.obj L)
    derivedHomAdjunction.hom.map
          (have this := (𝟙 (A L).1, DerivedCategory.Q.map (ι L));
          this) ≫
        (derivedHomAdjunction.homIso P (resolution L)).hom ≫
          DerivedCategory.Q.map
            (precomp R P' P (resolution L) f ≫ postcomp R P' (resolution L) (resolution L') k) =
      ((comparisonIso P L).hom ≫ DerivedCategory.Q.map (map P P' L L' f g)) ≫
        DerivedCategory.Q.map (postcomp R P' L' (resolution L') (ι L')) := by
  intro A
  refine (Category.assoc _ _ _).symm.trans
    (congr($((comparisonIso_hom_postcomp P L).symm) ≫ _).trans ?_)
  rw [Category.assoc, ← Functor.map_comp, ← hc, Functor.map_comp, Q_postcomp_eq P' _ _ hsq,
    ← Functor.map_comp, postcomp_comp, map, ← precomp_postcomp, Category.assoc,
      ← Functor.map_comp, Category.assoc]

private lemma comparisonIso_naturality (P P' L L' : CochainComplex (ModuleCat.{u} R) ℤ)
    [P.IsKProjective] [P'.IsKProjective] (f : P' ⟶ P) (g : L ⟶ L') :
    (derivedHomAdjunction (R := R)).hom.map
        ((DerivedCategory.Q.map f).op, DerivedCategory.Q.map g) ≫ (comparisonIso P' L').hom =
      (comparisonIso P L).hom ≫ DerivedCategory.Q.map (map P P' L L' f g) := by
  obtain ⟨k, hk⟩ := DerivedCategory.Q_map_surjective_of_isKInjective (resolution L) (resolution L')
    (inv (DerivedCategory.Q.map (ι L)) ≫ DerivedCategory.Q.map g ≫ DerivedCategory.Q.map (ι L'))
  have hsq : DerivedCategory.Q.map (ι L ≫ k) = DerivedCategory.Q.map (g ≫ ι L') := by
    simp only [Functor.map_comp, hk, IsIso.hom_inv_id_assoc]
  let A (L : CochainComplex (ModuleCat.{u} R) ℤ) :=
    (Opposite.op (DerivedCategory.Q.obj P), DerivedCategory.Q.obj L)
  let A' (L : CochainComplex (ModuleCat.{u} R) ℤ) :=
    (Opposite.op (DerivedCategory.Q.obj P'), DerivedCategory.Q.obj L)
  have hD : (derivedHomAdjunction (R := R)).hom.map (show A L ⟶ A' L' from
          ((DerivedCategory.Q.map f).op, DerivedCategory.Q.map g)) ≫
        (derivedHomAdjunction (R := R)).hom.map (show A' L' ⟶ A' (resolution L') from
          (𝟙 _, DerivedCategory.Q.map (ι L'))) =
      (derivedHomAdjunction (R := R)).hom.map (show A L ⟶ A (resolution L) from
          (𝟙 _, DerivedCategory.Q.map (ι L))) ≫
        (derivedHomAdjunction (R := R)).hom.map (show A (resolution L) ⟶ A' (resolution L') from
          ((DerivedCategory.Q.map f).op, DerivedCategory.Q.map k)) := by
    rw [← Functor.map_comp, ← Functor.map_comp, prod_comp, prod_comp, ← Functor.map_comp,
      ← Functor.map_comp, hsq, Category.comp_id, Category.id_comp]
  have hn : _ ≫ ((derivedHomAdjunction (R := R)).homIso P' (resolution L')).hom = _ :=
    (derivedHomAdjunction (R := R)).homIso_naturality f k
  have hc : precomp R P' P L f ≫ postcomp R P' L _ (ι L ≫ k) =
      postcomp R P L _ (ι L) ≫ precomp R P' P _ f ≫ postcomp R P' _ _ k := by
    rw [postcomp_comp, ← Category.assoc, precomp_postcomp, Category.assoc]
  rw [← cancel_mono (DerivedCategory.Q.map (postcomp R P' L' (resolution L') (ι L'))),
    Category.assoc, comparisonIso_hom_postcomp]
  refine (Category.assoc _ _ _).symm.trans (congr($hD ≫ _).trans ?_)
  refine (Category.assoc _ _ _).trans (congr(_ ≫ $hn).trans ?_)
  exact comparisonIso_naturality_aux hsq hc

end Comparison

/-- **Stacks 0A66**.  For a bounded above complex `P` of projective modules, `Hom^•(P, L)`
represents `RHom(P, L)`. -/
@[stacks 0A66, no_expose]
def projectiveHomComparison {R : Type u} [CommRing R]
    [HasDerivedCategory.{w} (ModuleCat.{u} R)] : ProjectiveHomComparison R where
  iso P L d _ _ := by
    letI := CochainComplex.isKProjective_of_projective P d
    exact comparisonIso P L
  naturality P P' L L' d d' _ _ _ _ f g := by
    let := CochainComplex.isKProjective_of_projective P d
    let := CochainComplex.isKProjective_of_projective P' d'
    exact comparisonIso_naturality P P' L L' f g
  iso_eq_homIso P I d _ _ _ := by
    let := CochainComplex.isKProjective_of_projective P d
    exact comparisonIso_eq_homIso P I

/-- **Stacks 0A66**, with a free universe for the modules, over the ring `ULift R`.  It is an
abbreviation: a case of `projectiveHomComparison`. -/
@[stacks 0A66]
abbrev projectiveHomComparisonULift {R : Type u} [CommRing R]
    [HasDerivedCategory.{w} (ModuleCat.{max u v} (ULift.{v} R))] :
    ProjectiveHomComparison (ULift.{v} R) :=
  projectiveHomComparison

end DCAG.DerivedHom
