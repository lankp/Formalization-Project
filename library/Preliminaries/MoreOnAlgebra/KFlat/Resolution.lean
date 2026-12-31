/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/KFlat/Resolution.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.TensorComplex.Monoidal
public import Preliminaries.MoreOnAlgebra.KFlat.LargeUniverse
public import Preliminaries.MoreOnAlgebra.HomologyColimit
public import Preliminaries.DerivedCategories.DerivedCategory.UnboundedComplexes.TruncGEResolutions
public import Preliminaries.DerivedCategories.DerivedCategory.UnboundedComplexes.LeftDerivedFunctor
public import Mathlib.RingTheory.RingHom.FaithfullyFlat
public import Mathlib.LinearAlgebra.TensorProduct.Prod
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Colimit.Ring
public import Mathlib.Algebra.Category.ModuleCat.Adjunctions
public import Preliminaries.DerivedCategories.Shift.ComputesShift
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Preliminaries.CommutativeAlgebra.Flat.DirectLimit
public import Preliminaries.DerivedCategories.DerivedCategory.UnboundedComplexes.PCellularComplexes
public import Preliminaries.MoreOnAlgebra.KFlat.Flat
public import Preliminaries.Tags.StacksAttribute

/-!
# K-flat resolutions and K-flat factorizations

Let `R` be a commutative ring. Every cochain complex of `R`-modules receives a
termwise-surjective quasi-isomorphism from a K-flat complex whose terms are flat modules
(Stacks 06Y4). Consequently every morphism out of a K-flat complex factors, up to homotopy,
through a K-flat complex which maps to the target by a quasi-isomorphism (Stacks 0G6M).

## Main results

* `CochainComplex.KFlat.exists_kFlat_resolution`: every cochain complex of `R`-modules admits a
  termwise-surjective quasi-isomorphism from a K-flat complex with flat terms.
* `CochainComplex.KFlat.exists_kFlat_representative`: every object of the derived category of
  `R`-modules is isomorphic to the image of a K-flat cochain complex.

## References

* [The Stacks Project, Tag 06Y4](https://stacks.math.columbia.edu/tag/06Y4)
* [The Stacks Project, Tag 0G6M](https://stacks.math.columbia.edu/tag/0G6M)
-/

@[expose] public section

open CategoryTheory

universe u v w x

namespace CochainComplex.KFlat

/-! ### K-flat resolutions (Stacks 06Y4) -/

section Resolution

open Limits

/-- A sequential colimit of flat modules is flat, by Stacks 05UT read on the direct limit of
the directed system of its values: the colimit of `F : ℕ ⥤ ModuleCat R` is the direct limit of
the system `F.obj n` over `ULift ℕ`, and `Module.Flat.directLimit` applies to that. -/
lemma flat_colimit {R : Type u} [CommRing R] (F : ℕ ⥤ ModuleCat.{max u x} R)
    (hF : ∀ n, Module.Flat R (F.obj n)) :
    Module.Flat R (CategoryTheory.Limits.colimit F : ModuleCat R) := by
  let E : ULift.{max u x} ℕ ≌ ℕ := ULift.orderIso.equivalence
  let G : ULift.{max u x} ℕ ⥤ ModuleCat.{max u x} R := E.functor ⋙ F
  let f : (i j : ULift.{max u x} ℕ) → i ≤ j → (G.obj i : Type (max u x)) →ₗ[R] G.obj j :=
    fun i j h ↦ (G.map (homOfLE h)).hom
  let : DirectedSystem (fun i ↦ (G.obj i : Type (max u x)))
      (fun {_ _} h ↦ f _ _ h) := by
    refine ⟨fun _ y ↦ by simp [f], fun a b d hab hbd y ↦ ?_⟩
    have h : G.map (homOfLE (hab.trans hbd)) =
        G.map (homOfLE hab) ≫ G.map (homOfLE hbd) := by
      rw [← G.map_comp]
      congr 1
    exact (congr($h y)).symm
  let _ : ∀ i, Module.Flat R (G.obj i) := fun i ↦ hF i.down
  have hd : Module.Flat R (Module.DirectLimit (fun i ↦ (G.obj i : Type (max u x))) f) :=
    Module.Flat.directLimit (fun i ↦ (G.obj i : Type (max u x))) f
  let c := (Limits.colimit.cocone F).whisker E.functor
  have hc : IsColimit c := (Limits.colimit.isColimit F).whiskerEquivalence E
  let e := ((ModuleCat.directLimitIsColimit (R := R)
    (fun i ↦ (G.obj i : Type (max u x))) f).coconePointUniqueUpToIso hc).toLinearEquiv
  exact @Module.Flat.of_linearEquiv R _ _ _ _ _ _ _ hd e.symm

/-- The map from the colimit is surjective in each degree. -/
private theorem epi_f_of_colimit {R : Type u} [CommRing R]
    {M : CochainComplex (ModuleCat.{max u v} R) ℤ} {Q : ℕ → CochainComplex (ModuleCat R) ℤ}
    {q : (n : ℕ) → Q n ⟶ M.truncLE (↑n : ℤ)} (g : (n : ℕ) → Q n ⟶ Q (n + 1))
    (hepi : ∀ (n : ℕ) (i : ℤ), Epi ((q n).f i)) {c : Cocone (Functor.ofSequence g)} {α : c.pt ⟶ M}
    (hα : ∀ n : ℕ, c.ι.app n ≫ α = q n ≫ M.ιTruncLE (n : ℤ)) {i : ℤ} : Epi (α.f i) := by
  let n := i.toNat + 1
  have hi : i ≤ (n : ℕ) := by dsimp [n]; lia
  have : Epi ((q n).f i) := hepi n i
  have hpre : (ComplexShape.embeddingUpIntLE (n : ℤ)).op.f
      ((n : ℤ) - i).natAbs = i := by
    change (n : ℤ) - (((n : ℤ) - i).natAbs : ℤ) = i
    lia
  have hnotboundary : ¬ (ComplexShape.embeddingUpIntLE (n : ℤ)).op.BoundaryGE
      ((n : ℤ) - i).natAbs := by
    rw [ComplexShape.Embedding.op_boundaryGE_iff,
      ComplexShape.boundaryLE_embeddingUpIntLE_iff]
    have hdiff : 0 < (n : ℤ) - i := by dsimp [n]; lia
    simpa only [Int.natAbs_eq_zero] using
      (show (n : ℤ) - i ≠ 0 by lia)
  have : IsIso ((M.op.πTruncGE
      (ComplexShape.embeddingUpIntLE (n : ℤ)).op).f i) := by
    dsimp only [HomologicalComplex.πTruncGE, HomologicalComplex.truncGE]
    rw [ComplexShape.Embedding.isIso_liftExtend_f_iff _ _ _ hpre]
    exact M.op.isIso_restrictionToTruncGE' _ _ hnotboundary
  have : IsIso ((M.ιTruncLE (n : ℤ)).f i) := by
    change IsIso ((M.op.πTruncGE
      (ComplexShape.embeddingUpIntLE (n : ℤ)).op).f i).unop
    infer_instance
  have : Epi ((c.ι.app n).f i ≫ α.f i) := by
    rw [← HomologicalComplex.comp_f, hα n, HomologicalComplex.comp_f]
    exact (epi_comp_iff_of_isIso _ _).2 (hepi n i)
  exact epi_of_epi ((c.ι.app n).f i) (α.f i)

/-- Each complex of the sequence is K-flat. -/
private theorem kFlat_of_strictlyLE {R : Type u} [CommRing R]
    {Q : ℕ → CochainComplex (ModuleCat R) ℤ} (hle : ∀ (n : ℕ), (Q n).IsStrictlyLE (↑n : ℤ))
    (hQflat : ∀ n i, Module.Flat R ((Q n).X i)) (n : _) : (Q n).KFlat := by
  let : (Q n).IsStrictlyLE (n : ℤ) := hle n
  let := hQflat n
  exact kFlat_of_flat (Q n) n

/-- A filtered colimit of complexes with flat terms has flat terms. -/
private theorem flat_colimit_X {R : Type u} [CommRing R]
    (D : ℕ ⥤ CochainComplex (ModuleCat.{max u v} R) ℤ) (h : ∀ n i, Module.Flat R ((D.obj n).X i))
    (i : ℤ) : Module.Flat R ((colimit D).X i) := by
  have : Module.Flat R (colimit (D ⋙ HomologicalComplex.eval _ _ i) : ModuleCat R) :=
    flat_colimit _ fun n ↦ h n i
  exact .of_linearEquiv (preservesColimitIso (HomologicalComplex.eval _ _ i) D).toLinearEquiv

/-- Stacks 06Y4. Every cochain complex of modules admits a termwise-surjective
quasi-isomorphism from a K-flat complex with flat terms. -/
@[stacks 06Y4]
theorem exists_kFlat_resolution {R : Type u} [CommRing R]
    (M : CochainComplex (ModuleCat.{max u v} R) ℤ) :
    ∃ (K : CochainComplex (ModuleCat.{max u v} R) ℤ) (f : K ⟶ M),
      K.KFlat ∧
        (∀ n : ℤ, Module.Flat R (K.X n)) ∧
        QuasiIso f ∧
        ∀ n : ℤ, Function.Surjective (f.f n).hom := by
  let P : ObjectProperty (ModuleCat.{max u v} R) := fun X ↦ Projective X
  let : P.ContainsZero := ⟨ModuleCat.of R (Fin 0 → ULift.{v} R),
    ModuleCat.isZero_of_subsingleton _, inferInstance⟩
  obtain ⟨Q, q, g, hq, hepi, hle, hflat, -, hladder⟩ :=
    CochainComplex.exists_sequence_quasiIso_truncLE P
      (fun X Y (_ : Projective X) (_ : Projective Y) ↦ (inferInstance : Projective (X ⊞ Y)))
      (fun X ↦ ⟨Projective.over X, inferInstance, Projective.π X, inferInstance⟩) M
  let D := Functor.ofSequence g
  let c := colimit.cocone D
  have hc : IsColimit c := colimit.isColimit D
  let s : Cocone D := Cocone.mk M
    (NatTrans.ofSequence (fun n ↦ q n ≫ M.ιTruncLE (n : ℤ)) (fun n ↦ by
      rw [Functor.ofSequence_map_homOfLE_succ, Functor.const_obj_map]
      exact (hladder n).trans (Category.comp_id _).symm))
  let α : c.pt ⟶ M := hc.desc s
  have hα : ∀ n : ℕ, c.ι.app n ≫ α = q n ≫ M.ιTruncLE (n : ℤ) := fun n ↦ hc.fac s n
  have hqi : QuasiIso α :=
    let : AB5OfSize.{0, 0, max u v, max u v + 1} AddCommGrpCat.{max u v} :=
      AB5OfSize_of_univLE.{0, 0, max u v, max u v} AddCommGrpCat.{max u v}
    let : HasExactColimitsOfShape ℕ (ModuleCat.{max u v} R) :=
      HasExactColimitsOfShape.domain_of_functor ℕ
        (forget₂ (ModuleCat.{max u v} R) AddCommGrpCat.{max u v})
    DCAG.UnboundedLeftDerivedFunctor.quasiIso_of_isColimit_of_quasiIso_truncLE q hq hc α hα
  have hQflat : ∀ n i, Module.Flat R ((Q n).X i) := fun n i ↦ by
    let : Projective ((Q n).X i) := hflat n i
    infer_instance
  refine ⟨c.pt, α, kFlat_colimit D (kFlat_of_strictlyLE hle hQflat), flat_colimit_X D hQflat,
    hqi, fun i ↦ ?_⟩
  rw [← ModuleCat.epi_iff_surjective]
  exact epi_f_of_colimit g hepi hα

end Resolution

/-! ### K-flat representatives of objects of the derived category -/

section Representative

/-- Every object of the derived category of `R`-modules is isomorphic to the image of a K-flat
cochain complex: any complex representing it admits a K-flat resolution, which is a
quasi-isomorphism and therefore becomes invertible in the derived category. -/
theorem exists_kFlat_representative {R : Type u} [CommRing R]
    [HasDerivedCategory.{w} (ModuleCat.{max u v} R)]
    (X : DerivedCategory (ModuleCat.{max u v} R)) :
    ∃ P : CochainComplex (ModuleCat.{max u v} R) ℤ,
      P.KFlat ∧ Nonempty (DerivedCategory.Q.obj P ≅ X) := by
  obtain ⟨P, f, hP, -, hf, -⟩ :=
    exists_kFlat_resolution (DerivedCategory.Q.objPreimage X)
  have := hf
  exact ⟨P, hP,
    ⟨asIso (DerivedCategory.Q.map f) ≪≫ DerivedCategory.Q.objObjPreimageIso X⟩⟩

end Representative

end CochainComplex.KFlat
