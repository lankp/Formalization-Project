/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Picard/HilbertSymmetricPower.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; part of a file; texts, proofs.
-/
module

public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.RankComp
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFreeProper
public import SchemeTheory.PicardSchemesOfCurves.HilbertFunctor.DegreeZero
public import SchemeTheory.PicardSchemesOfCurves.HilbertFunctor.PointAddition
public import SchemeTheory.Varieties.FibrePower

/-!
# The morphism from the fibre power of a curve to its Hilbert scheme

Let $X \to S$ be separated and smooth of relative dimension one, and let $H_d$ represent
$\mathrm{Hilb}^d_{X/S}$ for every $d$. The morphism $\pi : X^n \to H_n$,
$(x_1, \dots, x_n) \mapsto [x_1] + \dots + [x_n]$, is finite locally free of degree $n!$.

## Main definitions

* `DCAG.Hilbert.familyOfPoints`: the Hilbert family $[x_1] + \dots + [x_n]$.
* `DCAG.Hilbert.symmetricPowerMap`: the morphism $\pi$.

## Main results

* `DCAG.Hilbert.symmetricPowerMap_succ`: $\pi_{n+1}$ is the composite of $\pi_n \times \mathrm{id}$
  and the addition of a point.
* `DCAG.Hilbert.isFiniteLocallyFreeOfRank_symmetricPowerMap`: $\pi$ is finite locally free of degree
  $n!$.

## References

* [Stacks Project, Tag 0FH9](https://stacks.math.columbia.edu/tag/0FH9)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Nat

universe u

namespace DCAG.IdealSheaf

/-- The inverse image of ideal sheaves commutes with finite products. -/
theorem comap_prod {Y Z : Scheme.{u}} {ι : Type*} (s : Finset ι) (I : ι → Z.IdealSheafData)
    (f : Y ⟶ Z) : (∏ i ∈ s, I i).comap f = ∏ i ∈ s, (I i).comap f :=
  map_prod ({ toFun J := J.comap f
              map_one' := Scheme.IdealSheafData.comap_top f
              map_mul' J K := comap_mul J K f } : Z.IdealSheafData →* Y.IdealSheafData) I s

end DCAG.IdealSheaf

namespace DCAG.Hilbert

open DCAG.Scheme

variable {S : Scheme.{u}}

/-- **The Hilbert family `[x₁] + ⋯ + [xₙ]`** of degree `n`: the sum of the graphs of `xᵢ : T ⟶ X`.
-/
def familyOfPoints (X T : Over S) [SmoothOfRelativeDimension 1 X.hom] [IsSeparated X.hom] :
    {n : ℕ} → (Fin n → (T ⟶ X)) → HilbertFamily X T n
  | 0, _ => familyZero X T
  | _ + 1, x => familyAddPoint X T (familyOfPoints X T fun i ↦ x i.succ) (x 0)
      (isClosedImmersion_pointGraph_of_isSeparated X T (x 0))

/-- The ideal sheaf of `[x₁] + ⋯ + [xₙ]` is the product of those of the graphs. -/
theorem familyOfPoints_ideal (X T : Over S) [SmoothOfRelativeDimension 1 X.hom]
    [IsSeparated X.hom] {n : ℕ} (x : Fin n → (T ⟶ X)) :
    (familyOfPoints X T x).ideal = ∏ i, pointIdeal X T (x i) := by
  induction n with
  | zero => exact Finset.prod_empty.symm
  | succ n ih =>
    rw [familyOfPoints, familyAddPoint_ideal, ih, Fin.prod_univ_succ, mul_comm]

variable {X : Over S} [SmoothOfRelativeDimension 1 X.hom] [IsSeparated X.hom]
  {H : ℕ → Over S} (hH : ∀ d, RepresentsHilbertFunctorOfRank X (H d) d)

/-- **The morphism `π : Xⁿ ⟶ Hilb^n_{X/S}`, `(x₁, …, xₙ) ↦ [x₁] + ⋯ + [xₙ]`** [Stacks, Section
0FH9]. -/
def symmetricPowerMap (n : ℕ) : (∏ᶜ fun _ : Fin n ↦ X) ⟶ H n :=
  (hH n).family.symm (familyOfPoints X _ fun i ↦ Pi.π (fun _ : Fin n ↦ X) i)

/-- The ideal sheaf of the Hilbert family of `(x₁, …, xₙ) ≫ π` is the product of those of the graphs
of the `xᵢ`. -/
theorem family_comp_symmetricPowerMap_ideal (n : ℕ) {T : Over S}
    (g : T ⟶ ∏ᶜ fun _ : Fin n ↦ X) :
    ((hH n).family (g ≫ symmetricPowerMap hH n)).ideal =
      ∏ i, pointIdeal X T (g ≫ Pi.π (fun _ : Fin n ↦ X) i) := by
  rw [(hH n).naturality, symmetricPowerMap, Equiv.apply_symm_apply, familyOfPoints_ideal,
    DCAG.IdealSheaf.comap_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have := isClosedImmersion_pointGraph_of_isSeparated X _ (Pi.π (fun _ : Fin n ↦ X) i)
  exact pointIdeal_comap_familyBaseChangeMap X g _

/-- The ideal sheaf of the Hilbert family of `π` is the product of those of the graphs of the
projections. -/
theorem symmetricPowerMap_family_ideal (n : ℕ) :
    ((hH n).family (symmetricPowerMap hH n)).ideal =
      ∏ i, pointIdeal X _ (Pi.π (fun _ : Fin n ↦ X) i) := by
  simpa using family_comp_symmetricPowerMap_ideal hH n (𝟙 _)

/-- **The morphism `π_{n+1}` is the composite `X^{n+1} ≅ Xⁿ ×_S X ⟶ H n ×_S X ⟶ H (n + 1)`** of `π_n
× id` and `(D, x) ↦ D + Γ_x`. -/
theorem symmetricPowerMap_succ (n : ℕ) :
    symmetricPowerMap hH (n + 1) = (fibrePowerSuccIso X n).hom ≫
      prod.map (symmetricPowerMap hH n) (𝟙 X) ≫ addPoint (hH n) (hH (n + 1)) := by
  refine (hH (n + 1)).family.injective (HilbertFamily.ext ?_)
  have e1 : ((fibrePowerSuccIso X n).hom ≫ prod.map (symmetricPowerMap hH n) (𝟙 X)) ≫
      prod.fst = (Pi.lift fun i ↦ Pi.π (fun _ : Fin (n + 1) ↦ X) i.succ) ≫
        symmetricPowerMap hH n := by
    simp [fibrePowerSuccIso]
  have e2 : ((fibrePowerSuccIso X n).hom ≫ prod.map (symmetricPowerMap hH n) (𝟙 X)) ≫
      prod.snd = Pi.π (fun _ : Fin (n + 1) ↦ X) 0 := by
    simp [fibrePowerSuccIso]
  rw [symmetricPowerMap_family_ideal, ← Category.assoc,
    isPointAddition_addPoint (hH n) (hH (n + 1)) _ _, e1, e2,
    family_comp_symmetricPowerMap_ideal, Fin.prod_univ_succ, mul_comm]
  simp

/-- The morphism `π₀` is an isomorphism. -/
theorem isIso_symmetricPowerMap_zero : IsIso (symmetricPowerMap hH 0) := by
  refine ⟨Pi.lift fun i ↦ Fin.elim0 i, Pi.hom_ext _ _ fun i ↦ Fin.elim0 i, ?_⟩
  refine (hH 0).family.injective (HilbertFamily.ext ?_)
  rw [HilbertFamily.ideal_eq_top, HilbertFamily.ideal_eq_top]

/-- **The morphism `π : Xⁿ ⟶ Hilb^n_{X/S}` is finite locally free of degree `n!`.** -/
instance isFiniteLocallyFreeOfRank_symmetricPowerMap (n : ℕ) :
    Morphisms.IsFiniteLocallyFreeOfRank (symmetricPowerMap hH n).left n ! := by
  induction n with
  | zero =>
    have := isIso_symmetricPowerMap_zero hH
    have : IsIso (symmetricPowerMap hH 0).left := (Over.forget S).map_isIso _
    exact Morphisms.isFiniteLocallyFreeOfRank_one_of_isIso _
  | succ n ih =>
    have h1 : Morphisms.IsFiniteLocallyFreeOfRank
        (prod.map (symmetricPowerMap hH n) (𝟙 X)).left n ! :=
      Morphisms.IsFiniteLocallyFreeOfRank.of_isPullback (isPullback_prod_fst_prodMap_left X _)
    have h2 : Morphisms.IsFiniteLocallyFreeOfRank (addPoint (hH n) (hH (n + 1))).left (n + 1) :=
      (isPointAddition_addPoint _ _).isFiniteLocallyFreeOfRank_left
    have h3 := Morphisms.IsFiniteLocallyFreeOfRank.comp
      (prod.map (symmetricPowerMap hH n) (𝟙 X)).left (addPoint (hH n) (hH (n + 1))).left
      (n !) (n + 1)
    have h4 := Morphisms.isFiniteLocallyFreeOfRank_precomp
      ((Over.forget S).mapIso (fibrePowerSuccIso X n)) _ h3
    rw [symmetricPowerMap_succ, Over.comp_left, Over.comp_left, Nat.factorial_succ, mul_comm]
    exact h4

/-- The morphism `π : Xⁿ ⟶ Hilb^n_{X/S}` is finite. -/
instance isFinite_symmetricPowerMap (n : ℕ) : IsFinite (symmetricPowerMap hH n).left :=
  DCAG.Morphisms.isFinite_of_isFiniteLocallyFreeOfRank _ n !

end DCAG.Hilbert

end
