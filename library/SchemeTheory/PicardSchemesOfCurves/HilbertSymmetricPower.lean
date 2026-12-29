/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Picard/HilbertSymmetricPower.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.AlgClosed.Basic
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.GroupWithZero.Action
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.GroupTheory.Perm.Support
public import Preliminaries.SheavesOfModules.PicardGroup.Pullback
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.RingTheory.Flat.Rank
public import SchemeTheory.ChowHomologyAndChernClasses.VoevodskyNilpotence.NormGroupTensorChart
public import SchemeTheory.Divisors.Norm.Basic
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.RankSections
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFreeProper
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.RingTheory.Algebraic.Integral
public import Mathlib.RingTheory.Norm.Transitivity
public import Preliminaries.CommutativeAlgebra.Norm.Projective
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.RankComp
public import SchemeTheory.PicardSchemesOfCurves.HilbertSchemeSmoothness
public import SchemeTheory.Varieties.Smooth.GeometricallyReducedFibres

/-!
# The morphism `π : Xⁿ ⟶ Sⁿ(X)` of Stacks 0FH9

Let `X ⟶ S` be separated and smooth of relative dimension one, and let `H d` represent the
Hilbert functor of points `Hilb^d_{X/S}` for every `d`. Stacks 0FH9 writes
`Sⁿ(X) = Hilb^n_{X/S}` and uses the canonical morphism

  `π : Xⁿ ⟶ Sⁿ(X)`,   `(x₁, …, xₙ) ↦ [x₁] + ⋯ + [xₙ]`,

asserting that it is `Sₙ`-invariant and finite flat of degree `n!`, and that `Sₙ` acts faithfully
on `Xⁿ`. This file constructs `π` and proves those properties, together with the integrality of
`Xⁿ` that the norm computation of the source needs, and assembles them into the computation
`π^*(Norm_π ℒ₁) = (ℒ₁ ⊗ ⋯ ⊗ ℒₙ)^{⊗(n-1)!}` for this `π`.

## Main definitions

* `DCAG.Hilbert.familyOfPoints` — the family `[x₁] + ⋯ + [xₙ]` of `n` relative points.
* `DCAG.Hilbert.symmetricPowerMap` — the morphism `π : Xⁿ ⟶ H n` classifying
  `Σᵢ Γ_{prᵢ}`.
* `DCAG.Scheme.fibrePowerSuccIso` — `X^{n+1} ≅ Xⁿ ×_S X`.

## Main results

* `DCAG.Hilbert.symmetricPowerMap_succ` — `π_{n+1}` is `π_n × id` followed by point addition.
* `DCAG.Hilbert.isFiniteLocallyFreeOfRank_symmetricPowerMap` — `π` is finite locally free of
  rank `n!`, and `DCAG.Hilbert.isFinite_symmetricPowerMap` — `π` is finite.
* `DCAG.Scheme.isIntegral_fibrePower` — `Xⁿ` is integral for `X` smooth and geometrically
  irreducible over a field.

## Implementation notes

*The representing schemes are parameters.* As in Stacks 0B9H, the statements take
`H : ℕ → Over S` together with `RepresentsHilbertFunctorOfRank X (H d) d` for every `d`; nothing
is chosen, and the results hold for every such family.

*How `π` is defined.* `π` is the morphism classifying `familyOfPoints` of the projections, so its
characterization is a computation with the naturality of the universal family. The degree is
proved by induction from Stacks 0B9G: `π_{n+1}` factors as the isomorphism
`X^{n+1} ≅ Xⁿ ×_S X`, the base change `π_n × id` of `π_n` (degree `n!`), and point addition
`H n ×_S X ⟶ H (n+1)` (degree `n + 1`), and ranks multiply in a composition.

*Geometric integrality.* For integrality of `Xⁿ` the curve is assumed smooth and geometrically
irreducible; geometric reducedness comes from smoothness. Then `Xⁿ ⟶ S` is smooth, hence `Xⁿ`
is reduced, and `Xⁿ` is irreducible by induction since `X ⟶ Spec k` is geometrically
irreducible and universally open.

## References

* [Stacks Project, Tag 0FH9](https://stacks.math.columbia.edu/tag/0FH9)
* [Stacks Project, Tag 0B9G](https://stacks.math.columbia.edu/tag/0B9G)
* [Stacks Project, Tag 0B9H](https://stacks.math.columbia.edu/tag/0B9H)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Nat
universe u

namespace DCAG.IdealSheaf

/-- **The inverse image of ideal sheaves commutes with finite products**, the empty product being
the unit ideal. -/
theorem comap_prod {Y Z : Scheme.{u}} {ι : Type*} (s : Finset ι)
    (I : ι → Z.IdealSheafData) (f : Y ⟶ Z) :
    (∏ i ∈ s, I i).comap f = ∏ i ∈ s, (I i).comap f :=
  map_prod ({ toFun := fun J : Z.IdealSheafData => J.comap f
              map_one' := Scheme.IdealSheafData.comap_top f
              map_mul' := fun J K => comap_mul J K f } :
    Z.IdealSheafData →* Y.IdealSheafData) I s

end DCAG.IdealSheaf

namespace DCAG.Scheme

variable {S : Scheme.{u}} (X : Over S)

/-- **Splitting off a factor of the fibre power.** `X^{n+1} ≅ Xⁿ ×_S X`, the first component
being the last `n` coordinates and the second component the coordinate `0`. -/
def fibrePowerSuccIso (n : ℕ) :
    (∏ᶜ fun _ : Fin (n + 1) => X) ≅ (∏ᶜ fun _ : Fin n => X) ⨯ X where
  hom := prod.lift (Pi.lift fun i => Pi.π (fun _ : Fin (n + 1) => X) i.succ)
    (Pi.π (fun _ : Fin (n + 1) => X) 0)
  inv := Pi.lift (Fin.cases prod.snd fun i => prod.fst ≫ Pi.π (fun _ : Fin n => X) i)
  hom_inv_id := Pi.hom_ext _ _ fun i => by
    cases i using Fin.cases <;> simp
  inv_hom_id := by
    refine prod.hom_ext (Pi.hom_ext _ _ fun i => ?_) ?_ <;> simp

/-- The empty fibre power is `S`: its structure morphism is an isomorphism. -/
theorem isIso_fibrePower_zero_hom : IsIso (∏ᶜ fun _ : Fin 0 => X).hom := by
  let r : (∏ᶜ fun _ : Fin 0 => X) ⟶ Over.mk (𝟙 S) := Over.homMk (∏ᶜ fun _ : Fin 0 => X).hom
  have : IsIso r := ⟨Pi.lift fun i => Fin.elim0 i, Pi.hom_ext _ _ fun i => Fin.elim0 i,
    Over.mkIdTerminal.hom_ext _ _⟩
  exact (Over.forget S).map_isIso r

/-- The structure morphism of `A ×_S X`, through the canonical fibre product. -/
theorem prod_hom_eq (A : Over S) :
    (A ⨯ X).hom = (Over.prodLeftIsoPullback A X).hom ≫ pullback.fst A.hom X.hom ≫ A.hom := by
  rw [Over.prodLeftIsoPullback_hom_fst_assoc, Over.w]

/-- `f × id : A ×_S X ⟶ B ×_S X` is the base change of `f : A ⟶ B` along the first projection,
on underlying schemes. -/
theorem isPullback_prod_fst_prodMap_left {A B : Over S} (f : A ⟶ B) :
    IsPullback (prod.fst : A ⨯ X ⟶ A).left (prod.map f (𝟙 X)).left f.left
      (prod.fst : B ⨯ X ⟶ B).left := by
  have h : IsPullback (prod.fst : A ⨯ X ⟶ A) (prod.map f (𝟙 X)) f prod.fst :=
    IsPullback.of_iso_pullback ⟨by simp⟩ (pullbackProdFstIsoProd f X).symm (by simp)
      (by rw [pullbackProdFstIsoProd, Iso.symm_hom, pullback.lift_snd])
  exact h.map (Over.forget S)

/-- The fibre power of a smooth `S`-scheme is smooth over `S`. -/
instance smooth_fibrePower_hom [Smooth X.hom] (n : ℕ) :
    Smooth (∏ᶜ fun _ : Fin n => X).hom := by
  induction n with
  | zero => have := isIso_fibrePower_zero_hom X; infer_instance
  | succ n ih =>
    have h : (∏ᶜ fun _ : Fin (n + 1) => X).hom = (fibrePowerSuccIso X n).hom.left ≫
        ((∏ᶜ fun _ : Fin n => X) ⨯ X).hom := (Over.w _).symm
    have : IsIso (fibrePowerSuccIso X n).hom.left := (Over.forget S).map_isIso _
    rw [h, prod_hom_eq]
    infer_instance

/-- The fibre power of a geometrically irreducible, universally open `S`-scheme over an
irreducible base is irreducible. -/
theorem irreducibleSpace_fibrePower [GeometricallyIrreducible X.hom] [UniversallyOpen X.hom]
    [IrreducibleSpace S] (n : ℕ) : IrreducibleSpace (∏ᶜ fun _ : Fin n => X).left := by
  induction n with
  | zero =>
    have := isIso_fibrePower_zero_hom X
    let e := (asIso (∏ᶜ fun _ : Fin 0 => X).hom).symm
    exact e.hom.surjective.irreducibleSpace e.hom.continuous
  | succ n ih =>
    have : IrreducibleSpace
        (Limits.pullback (∏ᶜ fun _ : Fin n => X).hom X.hom : Scheme.{u}) := inferInstance
    let e := ((Over.forget S).mapIso (fibrePowerSuccIso X n) ≪≫
      Over.prodLeftIsoPullback _ X).inv
    exact e.surjective.irreducibleSpace e.continuous

/-- **The fibre power of a smooth, geometrically irreducible scheme over a field is integral.**
It is reduced because it is smooth over a field, and irreducible because each factor is
geometrically irreducible. -/
theorem isIntegral_fibrePower {k : Type u} [Field k] (X : Over (Spec (.of k)))
    [Smooth X.hom] [GeometricallyIrreducible X.hom] (n : ℕ) :
    IsIntegral (∏ᶜ fun _ : Fin n => X).left := by
  have := irreducibleSpace_fibrePower X n
  have := geometricallyReduced_of_smooth (∏ᶜ fun _ : Fin n => X).hom
  have : IsReduced (∏ᶜ fun _ : Fin n => X).left :=
    GeometricallyReduced.isReduced_of_flat_of_isLocallyNoetherian (∏ᶜ fun _ : Fin n => X).hom
  exact (isIntegral_iff_irreducibleSpace_and_isReduced _).mpr ⟨‹_›, ‹_›⟩

end DCAG.Scheme

namespace DCAG.Hilbert

open DCAG.Scheme

variable {S : Scheme.{u}}

/-- **The family `[x₁] + ⋯ + [xₙ]`.** On a separated smooth relative curve, the sum of the graphs
of `n` relative points `xᵢ : T ⟶ X` is a degree-`n` family over `T`. It is built by adding the
points one at a time, starting from the empty family; its ideal is computed in
`DCAG.Hilbert.familyOfPoints_ideal`. -/
def familyOfPoints (X T : Over S) [SmoothOfRelativeDimension 1 X.hom] [IsSeparated X.hom] :
    {n : ℕ} → (Fin n → (T ⟶ X)) → HilbertFamily X T n
  | 0, _ => familyZero X T
  | _ + 1, x => familyAddPoint X T (familyOfPoints X T fun i => x i.succ) (x 0)
      (isClosedImmersion_pointGraph_of_isSeparated X T (x 0))

/-- The ideal of `[x₁] + ⋯ + [xₙ]` is the product of the ideals of the graphs. -/
theorem familyOfPoints_ideal (X T : Over S) [SmoothOfRelativeDimension 1 X.hom]
    [IsSeparated X.hom] {n : ℕ} (x : Fin n → (T ⟶ X)) :
    (familyOfPoints X T x).ideal = ∏ i, pointIdeal X T (x i) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [familyOfPoints, familyAddPoint_ideal, ih, Fin.prod_univ_succ, mul_comm]

variable {X : Over S} [SmoothOfRelativeDimension 1 X.hom] [IsSeparated X.hom]
  {H : ℕ → Over S} (hH : ∀ d, RepresentsHilbertFunctorOfRank X (H d) d)

/-- **The morphism `π : Xⁿ ⟶ Sⁿ(X) = Hilb^n_{X/S}` of Stacks 0FH9.** For a separated smooth
relative curve `X ⟶ S` and representing schemes `H d` of `Hilb^d_{X/S}`, the morphism
`Xⁿ ⟶ H n` classifying the family `Σᵢ Γ_{prᵢ}`, so that `(x₁, …, xₙ) ↦ [x₁] + ⋯ + [xₙ]`
(`DCAG.Hilbert.family_comp_symmetricPowerMap`). -/
def symmetricPowerMap (n : ℕ) : (∏ᶜ fun _ : Fin n => X) ⟶ H n :=
  (hH n).family.symm (familyOfPoints X _ fun i => Pi.π (fun _ : Fin n => X) i)

/-- The ideal of the family classified by `g ≫ π`, for `g = (x₁, …, xₙ) : T ⟶ Xⁿ`, is the product
of the ideals of the graphs of the `xᵢ`. -/
theorem family_comp_symmetricPowerMap_ideal (n : ℕ) {T : Over S}
    (g : T ⟶ ∏ᶜ fun _ : Fin n => X) :
    ((hH n).family (g ≫ symmetricPowerMap hH n)).ideal =
      ∏ i, pointIdeal X T (g ≫ Pi.π (fun _ : Fin n => X) i) := by
  rw [(hH n).naturality, symmetricPowerMap, Equiv.apply_symm_apply, familyOfPoints_ideal,
    DCAG.IdealSheaf.comap_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  have := isClosedImmersion_pointGraph_of_isSeparated X _ (Pi.π (fun _ : Fin n => X) i)
  exact pointIdeal_comap_familyBaseChangeMap X g _

/-- `π` classifies the family `Σᵢ Γ_{prᵢ}`: its ideal is the product over all `i` of the ideals
of the graphs of the projections. -/
theorem symmetricPowerMap_family_ideal (n : ℕ) :
    ((hH n).family (symmetricPowerMap hH n)).ideal =
      ∏ i, pointIdeal X _ (Pi.π (fun _ : Fin n => X) i) := by
  simpa using family_comp_symmetricPowerMap_ideal hH n (𝟙 _)

/-- **`π_{n+1}` through point addition.** `π_{n+1}` is the isomorphism `X^{n+1} ≅ Xⁿ ×_S X`,
followed by `π_n × id`, followed by the point-addition morphism `H n ×_S X ⟶ H (n + 1)` of
Stacks 0B9G. -/
theorem symmetricPowerMap_succ (n : ℕ) :
    symmetricPowerMap hH (n + 1) = (fibrePowerSuccIso X n).hom ≫
      prod.map (symmetricPowerMap hH n) (𝟙 X) ≫ addPoint (hH n) (hH (n + 1)) := by
  refine (hH (n + 1)).family.injective (HilbertFamily.ext ?_)
  have e1 : ((fibrePowerSuccIso X n).hom ≫ prod.map (symmetricPowerMap hH n) (𝟙 X)) ≫
      prod.fst = (Pi.lift fun i => Pi.π (fun _ : Fin (n + 1) => X) i.succ) ≫
        symmetricPowerMap hH n := by
    simp [fibrePowerSuccIso]
  have e2 : ((fibrePowerSuccIso X n).hom ≫ prod.map (symmetricPowerMap hH n) (𝟙 X)) ≫
      prod.snd = Pi.π (fun _ : Fin (n + 1) => X) 0 := by
    simp [fibrePowerSuccIso]
  rw [symmetricPowerMap_family_ideal, ← Category.assoc,
    isPointAddition_addPoint (hH n) (hH (n + 1)) _ _, e1, e2,
    family_comp_symmetricPowerMap_ideal, Fin.prod_univ_succ, mul_comm]
  simp

/-- `π_0` is an isomorphism: both `X⁰` and `H 0` are `S`. -/
theorem isIso_symmetricPowerMap_zero : IsIso (symmetricPowerMap hH 0) := by
  refine ⟨Pi.lift fun i => Fin.elim0 i, Pi.hom_ext _ _ fun i => Fin.elim0 i, ?_⟩
  refine (hH 0).family.injective (HilbertFamily.ext ?_)
  rw [HilbertFamily.ideal_eq_top, HilbertFamily.ideal_eq_top]

/-- **`π : Xⁿ ⟶ Sⁿ(X)` is finite locally free of degree `n!`.** By induction on `n`, through
`DCAG.Hilbert.symmetricPowerMap_succ`: `π_n × id` is a base change of `π_n`, point addition
has degree `n + 1` (Stacks 0B9G), and degrees multiply in a composition. -/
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

/-- **`π : Xⁿ ⟶ Sⁿ(X)` is finite.** -/
instance isFinite_symmetricPowerMap (n : ℕ) : IsFinite (symmetricPowerMap hH n).left :=
  Morphisms.isFinite_of_isFiniteLocallyFreeOfRank _ n !

end DCAG.Hilbert

end
