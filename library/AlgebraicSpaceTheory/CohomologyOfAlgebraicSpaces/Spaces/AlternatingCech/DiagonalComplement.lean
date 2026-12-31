/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/AlternatingCech/DiagonalComplement.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Descent.AffineBaseCoveringSieveDescent
public import AlgebraicSpaceTheory.AlgebraicSpaces.Descent.AffineBaseCoveringSieveStepOne
public import AlgebraicSpaceTheory.AlgebraicSpaces.Descent.CandidateEtaleDescent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionPoints
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SurjectiveFpqcLocalAtTarget
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ClopenPointSetDecomposition
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleOpenOnPoints
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SpacesEtaleZeroLocus
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Topologies.SpacesEtaleStructureMorphism
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.FpqcCoveringBaseChange
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.FpqcCoveringComposition
public import Preliminaries.ModulesOnSites.Sheaf.PushforwardExact
public import Preliminaries.MoreOnAlgebra.Spaces.AlternatingCech.ExteriorPower
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Descent.AffineFlatChartCandidate
public import SchemeTheory.TopologiesOnSchemes.Fpqc.Subcanonical

/-!
# The complement of the diagonals in a self-product

Let `U ⟶ X` be an étale and separated morphism of algebraic spaces. The self-product `U^n` over `X`
is an object of the site of algebraic spaces étale over `X`. The locus where two factors agree is
the inverse image of the diagonal of `U ×_X U`, so it is open and closed, and the complement `W` of
all these loci is an open and closed subspace of `U^n`.

## Main definitions

* `AlgebraicGeometry.Space.SpacesEtale.selfProd`: the self-product `U^n` over `X`.
* `AlgebraicGeometry.Space.SpacesEtale.projPair`: a pair of projections `U^n ⟶ U ×_X U`.
* `AlgebraicGeometry.Space.SpacesEtale.collisionPoints`: the points of `U^n` at which two factors
  agree.
* `AlgebraicGeometry.Space.SpacesEtale.diagonalComplement`: the complement `W` of the diagonals, as
  an object of the site, with its inclusion `diagonalComplementι` in `U^n`.

## Main results

* `AlgebraicGeometry.Space.SpacesEtale.isOpen_diagonalComplementPoints` and
  `AlgebraicGeometry.Space.SpacesEtale.isClosed_diagonalComplementPoints`: the complement of the
  diagonals is open and closed.

## References

* [Stacks Project, Tag 0726](https://stacks.math.columbia.edu/tag/0726)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe v u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (X : AlgebraicSpaces B S hS)

/-- The image of a closed set of points under an isomorphism is closed. -/
theorem isClosed_image_pointsMap_of_iso {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (e : F ≅ G)
    {Z : Set (points B S hS F)} (hZ : IsClosed Z) :
    IsClosed (pointsMap B S hS F e.hom '' Z) := by
  have h₁ : Function.LeftInverse (pointsMap B S hS G e.inv) (pointsMap B S hS F e.hom) :=
    fun x ↦ by rw [← pointsMap_comp_apply, e.hom_inv_id, pointsMap_id, id_eq]
  have h₂ : Function.RightInverse (pointsMap B S hS G e.inv) (pointsMap B S hS F e.hom) :=
    fun x ↦ by rw [← pointsMap_comp_apply, e.inv_hom_id, pointsMap_id, id_eq]
  rw [Set.image_eq_preimage_of_inverse h₁ h₂]
  exact hZ.preimage (continuous_pointsMap B S hS e.inv)

/-- If all points of `G` map to the subset `T` of the points of `F`, then the image of `G ⟶ F` lies
in the subfunctor given by `T`. -/
theorem range_le_openSubspaceOfPoints {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (g : G ⟶ F)
    (T : Set (points B S hS F)) (h : ∀ y, pointsMap B S hS G g y ∈ T) :
    Subfunctor.range g ≤ openSubspaceOfPoints B S hS F T := by
  rw [Subfunctor.le_def]
  rintro A z ⟨y, rfl⟩
  rw [mem_openSubspaceOfPoints_iff]
  have he : yonedaEquiv.symm (g.app A y) = yonedaEquiv.symm y ≫ g := by
    apply yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, yonedaEquiv_comp, Equiv.apply_symm_apply]
  rw [he, pointsMap_comp]
  rintro w ⟨q, rfl⟩
  exact h _

namespace SpacesEtale

/-! ### Self-products on the spaces-étale site -/

/-- The site of algebraic spaces étale over `X` has finite limits. -/
instance hasFiniteLimits : HasFiniteLimits (SpacesEtale B S hS X) :=
  hasFiniteLimits_of_hasTerminal_and_pullbacks

/-- A morphism of the site of algebraic spaces étale over `X` is a morphism over `X`. -/
theorem hom_toSpaces_map_comp_structure {V U : SpacesEtale B S hS X} (f : V ⟶ U) :
    ((toSpaces B S hS X).map f).hom ≫ U.1.hom.hom = V.1.hom.hom :=
  congrArg (fun k : underlying B S hS X V ⟶ X ↦ k.hom)
    (toSpaces_map_comp_hom B S hS X f)

/-- The morphism of presheaves given by a composite is the composite. -/
theorem hom_toSpaces_map_comp {V W Z : SpacesEtale B S hS X} (f : V ⟶ W) (g : W ⟶ Z) :
    ((toSpaces B S hS X).map (f ≫ g)).hom =
      ((toSpaces B S hS X).map f).hom ≫ ((toSpaces B S hS X).map g).hom := by
  rw [CategoryTheory.Functor.map_comp]
  simp

/-- The morphism from `U` to the final object of the site is the structure morphism `U ⟶ X`. -/
theorem toSpaces_map_to_final (U : SpacesEtale B S hS X) (t : U ⟶ final B S hS X) :
    (toSpaces B S hS X).map t = U.1.hom :=
  (Category.comp_id _).symm.trans (Over.w ((inclusion B S hS X).map t))

/-- The self-product `U^n` over `X` of an algebraic space `U` étale over `X`. -/
abbrev selfProd (U : SpacesEtale B S hS X) (n : ℕ) : SpacesEtale B S hS X :=
  ∏ᶜ fun _ : Fin n ↦ U

/-- The fibre product `U ×_X U`, as an object of the site of algebraic spaces étale over `X`. -/
abbrev prodTwo (U : SpacesEtale B S hS X) : SpacesEtale B S hS X :=
  pullback (toFinal B S hS U) (toFinal B S hS U)

/-- The diagonal `U ⟶ U ×_X U`. -/
def diagTwo (U : SpacesEtale B S hS X) : U ⟶ prodTwo B S hS X U :=
  pullback.lift (𝟙 U) (𝟙 U) rfl

/-- The diagonal followed by the first projection is the identity. -/
@[simp]
theorem diagTwo_comp_fst (U : SpacesEtale B S hS X) :
    diagTwo B S hS X U ≫ pullback.fst (toFinal B S hS U) (toFinal B S hS U) = 𝟙 U :=
  pullback.lift_fst _ _ _

/-- The diagonal followed by the second projection is the identity. -/
@[simp]
theorem diagTwo_comp_snd (U : SpacesEtale B S hS X) :
    diagTwo B S hS X U ≫ pullback.snd (toFinal B S hS U) (toFinal B S hS U) = 𝟙 U :=
  pullback.lift_snd _ _ _

/-- The pair of projections `(π i, π j) : U^n ⟶ U ×_X U`. -/
def projPair (U : SpacesEtale B S hS X) (n : ℕ) (i j : Fin n) :
    selfProd B S hS X U n ⟶ prodTwo B S hS X U :=
  pullback.lift (Pi.π (fun _ : Fin n ↦ U) i) (Pi.π (fun _ : Fin n ↦ U) j)
    ((isTerminalFinal B S hS X).hom_ext _ _)

/-- The first component of `projPair U n i j` is the projection to the factor `i`. -/
@[simp]
theorem projPair_comp_fst (U : SpacesEtale B S hS X) (n : ℕ) (i j : Fin n) :
    projPair B S hS X U n i j ≫ pullback.fst (toFinal B S hS U) (toFinal B S hS U) =
      Pi.π (fun _ : Fin n ↦ U) i :=
  pullback.lift_fst _ _ _

/-- The second component of `projPair U n i j` is the projection to the factor `j`. -/
@[simp]
theorem projPair_comp_snd (U : SpacesEtale B S hS X) (n : ℕ) (i j : Fin n) :
    projPair B S hS X U n i j ≫ pullback.snd (toFinal B S hS U) (toFinal B S hS U) =
      Pi.π (fun _ : Fin n ↦ U) j :=
  pullback.lift_snd _ _ _

/-! ### The point set of the diagonal of `U ×_X U` -/

/-- The fibre product `U ×_X U`, as an algebraic space. -/
abbrev fibreSquare (U : SpacesEtale B S hS X) : AlgebraicSpaces B S hS :=
  AlgebraicSpaces.fiberProduct B S hS U.1.hom U.1.hom

/-- The relative diagonal of `U ⟶ X`, as a morphism of algebraic spaces. -/
def diagMk (U : SpacesEtale B S hS X) :
    underlying B S hS X U ⟶ fibreSquare B S hS X U :=
  ObjectProperty.homMk (pullback.diagonal U.1.hom.hom)

/-- The relative diagonal followed by the first projection is the identity. -/
@[simp]
theorem diagMk_comp_fst (U : SpacesEtale B S hS X) :
    diagMk B S hS X U ≫ (ObjectProperty.homMk (pullback.fst U.1.hom.hom U.1.hom.hom) :
      fibreSquare B S hS X U ⟶ underlying B S hS X U) = 𝟙 _ :=
  ObjectProperty.hom_ext _ (pullback.diagonal_fst U.1.hom.hom)

/-- The relative diagonal followed by the second projection is the identity. -/
@[simp]
theorem diagMk_comp_snd (U : SpacesEtale B S hS X) :
    diagMk B S hS X U ≫ (ObjectProperty.homMk (pullback.snd U.1.hom.hom U.1.hom.hom) :
      fibreSquare B S hS X U ⟶ underlying B S hS X U) = 𝟙 _ :=
  ObjectProperty.hom_ext _ (pullback.diagonal_snd U.1.hom.hom)

/-- The algebraic space given by `U ×_X U` in the site is the fibre product of algebraic spaces. -/
theorem isPullback_toSpaces_prodTwo (U : SpacesEtale B S hS X) :
    IsPullback ((toSpaces B S hS X).map
        (pullback.fst (toFinal B S hS U) (toFinal B S hS U)))
      ((toSpaces B S hS X).map (pullback.snd (toFinal B S hS U) (toFinal B S hS U)))
      U.1.hom U.1.hom := by
  have h := (IsPullback.of_hasPullback (toFinal B S hS U)
    (toFinal B S hS U)).map (toSpaces B S hS X)
  rw [toSpaces_map_to_final] at h
  exact h

/-- The isomorphism of the fibre product `U ×_X U` of algebraic spaces with that of the site. -/
abbrev fibreSquareIso (U : SpacesEtale B S hS X) :
    fibreSquare B S hS X U ≅ underlying B S hS X (prodTwo B S hS X U) :=
  (AlgebraicSpaces.isPullback_fiberProduct B S hS U.1.hom U.1.hom).isoIsPullback
    _ _ (isPullback_toSpaces_prodTwo B S hS X U)

/-- The diagonal in the site is the relative diagonal of `U ⟶ X`, up to `fibreSquareIso`. -/
theorem toSpaces_map_diagTwo (U : SpacesEtale B S hS X) :
    (toSpaces B S hS X).map (diagTwo B S hS X U) =
      diagMk B S hS X U ≫ (fibreSquareIso B S hS X U).hom := by
  have hsq := isPullback_toSpaces_prodTwo B S hS X U
  have hfp := AlgebraicSpaces.isPullback_fiberProduct B S hS U.1.hom U.1.hom
  refine hsq.hom_ext ?_ ?_
  · rw [Category.assoc, hfp.isoIsPullback_hom_fst, ← Functor.map_comp, diagTwo_comp_fst,
      CategoryTheory.Functor.map_id]
    exact (diagMk_comp_fst B S hS X U).symm
  · rw [Category.assoc, hfp.isoIsPullback_hom_snd, ← Functor.map_comp, diagTwo_comp_snd,
      CategoryTheory.Functor.map_id]
    exact (diagMk_comp_snd B S hS X U).symm

/-- The set of points of the diagonal of `U ×_X U` is open. -/
theorem isOpen_range_pointsMap_diagTwo (U : SpacesEtale B S hS X) :
    IsOpen (Set.range (pointsMap B S hS (underlying B S hS X U).1
      ((toSpaces B S hS X).map (diagTwo B S hS X U)).hom)) := by
  rw [← Set.image_univ]
  exact isOpenMap_pointsMap_of_isEtale B S hS _ (underlying B S hS X U).2
    (underlying B S hS X (prodTwo B S hS X U)).2
    (isEtale_toSpaces_map B S hS X (diagTwo B S hS X U)) _ isOpen_univ

/-- If `U` is separated over `X`, then the set of points of the diagonal of `U ×_X U` is closed. -/
theorem isClosed_range_pointsMap_diagTwo (U : SpacesEtale B S hS X)
    (hsep : IsSeparated B S hS U.1.hom.hom) :
    IsClosed (Set.range (pointsMap B S hS (underlying B S hS X U).1
      ((toSpaces B S hS X).map (diagTwo B S hS X U)).hom)) := by
  have hcl := isClosed_range_pointsMap_of_isClosedImmersion B S hS (fibreSquare B S hS X U).2
    (pullback.diagonal U.1.hom.hom) hsep
  have hcomp : ((toSpaces B S hS X).map (diagTwo B S hS X U)).hom =
      pullback.diagonal U.1.hom.hom ≫ (fibreSquareIso B S hS X U).hom.hom :=
    congrArg (fun k ↦ k.hom) (toSpaces_map_diagTwo B S hS X U)
  have h1 : pointsMap B S hS (underlying B S hS X U).1
        ((toSpaces B S hS X).map (diagTwo B S hS X U)).hom =
      pointsMap B S hS (fibreSquare B S hS X U).1 (fibreSquareIso B S hS X U).hom.hom ∘
        pointsMap B S hS (underlying B S hS X U).1 (pullback.diagonal U.1.hom.hom) :=
    (congrArg (fun k ↦ pointsMap B S hS (underlying B S hS X U).1 k) hcomp).trans
      (pointsMap_comp B S hS (underlying B S hS X U).1 (pullback.diagonal U.1.hom.hom)
        (fibreSquareIso B S hS X U).hom.hom)
  rw [h1, Set.range_comp]
  exact isClosed_image_pointsMap_of_iso B S hS
    ((ObjectProperty.ι (IsAlgebraicSpace B S hS)).mapIso (fibreSquareIso B S hS X U)) hcl

/-! ### The complement of the diagonals -/

/-- The points of `U^n` at which the factors `i` and `j` agree: the inverse image of the diagonal of
`U ×_X U`. -/
def collisionPoints (U : SpacesEtale B S hS X) (n : ℕ) (i j : Fin n) :
    Set (points B S hS (underlying B S hS X (selfProd B S hS X U n)).1) :=
  pointsMap B S hS (underlying B S hS X (selfProd B S hS X U n)).1
      ((toSpaces B S hS X).map (projPair B S hS X U n i j)).hom ⁻¹'
    Set.range (pointsMap B S hS (underlying B S hS X U).1
      ((toSpaces B S hS X).map (diagTwo B S hS X U)).hom)

/-- The set of points of `U^n` at which the factors `i` and `j` agree is open. -/
theorem isOpen_collisionPoints (U : SpacesEtale B S hS X) (n : ℕ) (i j : Fin n) :
    IsOpen (collisionPoints B S hS X U n i j) :=
  (isOpen_range_pointsMap_diagTwo B S hS X U).preimage (continuous_pointsMap B S hS _)

/-- If `U` is separated over `X`, then the set of points of `U^n` at which the factors `i` and `j`
agree is closed. -/
theorem isClosed_collisionPoints (U : SpacesEtale B S hS X) (n : ℕ)
    (hsep : IsSeparated B S hS U.1.hom.hom) (i j : Fin n) :
    IsClosed (collisionPoints B S hS X U n i j) :=
  (isClosed_range_pointsMap_diagTwo B S hS X U hsep).preimage (continuous_pointsMap B S hS _)

/-- The points of `U^n` at which no two factors agree. -/
def diagonalComplementPoints (U : SpacesEtale B S hS X) (n : ℕ) :
    Set (points B S hS (underlying B S hS X (selfProd B S hS X U n)).1) :=
  ⋂ p : {p : Fin n × Fin n // p.1 ≠ p.2}, (collisionPoints B S hS X U n p.1.1 p.1.2)ᶜ

/-- A point of `U^n` lies in the complement of the diagonals if and only if the factors `i` and `j`
do not agree at it for any `i ≠ j`. -/
theorem mem_diagonalComplementPoints_iff (U : SpacesEtale B S hS X) (n : ℕ)
    (x : points B S hS (underlying B S hS X (selfProd B S hS X U n)).1) :
    x ∈ diagonalComplementPoints B S hS X U n ↔
      ∀ i j : Fin n, i ≠ j → x ∉ collisionPoints B S hS X U n i j := by
  simp only [diagonalComplementPoints, Set.mem_iInter, Set.mem_compl_iff]
  exact ⟨fun h i j hij ↦ h ⟨(i, j), hij⟩, fun h p ↦ h p.1.1 p.1.2 p.2⟩

/-- If `U` is separated over `X`, then the complement of the diagonals in `U^n` is open. -/
theorem isOpen_diagonalComplementPoints (U : SpacesEtale B S hS X) (n : ℕ)
    (hsep : IsSeparated B S hS U.1.hom.hom) :
    IsOpen (diagonalComplementPoints B S hS X U n) :=
  isOpen_iInter_of_finite fun p ↦
    (isClosed_collisionPoints B S hS X U n hsep p.1.1 p.1.2).isOpen_compl

/-- The complement of the diagonals in `U^n` is closed. -/
theorem isClosed_diagonalComplementPoints (U : SpacesEtale B S hS X) (n : ℕ) :
    IsClosed (diagonalComplementPoints B S hS X U n) :=
  isClosed_iInter fun p ↦ (isOpen_collisionPoints B S hS X U n p.1.1 p.1.2).isClosed_compl

/-- The complement of the diagonals in `U^n`, as an open subspace. -/
def diagonalComplementSubspace (U : SpacesEtale B S hS X) (n : ℕ)
    (hsep : IsSeparated B S hS U.1.hom.hom) :
    {W : Subfunctor (underlying B S hS X (selfProd B S hS X U n)).1 //
      IsOpenSubspace B S hS W} :=
  ⟨openSubspaceOfPoints B S hS (underlying B S hS X (selfProd B S hS X U n)).1
      (diagonalComplementPoints B S hS X U n),
    isOpenSubspace_openSubspaceOfPoints B S hS
      (underlying B S hS X (selfProd B S hS X U n)).2 _
      (isOpen_diagonalComplementPoints B S hS X U n hsep)⟩

/-- The complement `W` of the diagonals in `U^n`, as an object of the site of algebraic spaces étale
over `X`. -/
@[stacks 0726 "the space W_p"]
def diagonalComplement (U : SpacesEtale B S hS X) (n : ℕ)
    (hsep : IsSeparated B S hS U.1.hom.hom) : SpacesEtale B S hS X :=
  openSubspaceObject B S hS X (selfProd B S hS X U n)
    (diagonalComplementSubspace B S hS X U n hsep)

/-- The inclusion of the complement of the diagonals in `U^n`. -/
def diagonalComplementι (U : SpacesEtale B S hS X) (n : ℕ)
    (hsep : IsSeparated B S hS U.1.hom.hom) :
    diagonalComplement B S hS X U n hsep ⟶ selfProd B S hS X U n :=
  openSubspaceInclusion B S hS X (selfProd B S hS X U n)
    (diagonalComplementSubspace B S hS X U n hsep)

/-- The points of `W` are the points of `U^n` at which no two factors agree. -/
theorem range_pointsMap_diagonalComplementι (U : SpacesEtale B S hS X) (n : ℕ)
    (hsep : IsSeparated B S hS U.1.hom.hom) :
    Set.range (pointsMap B S hS
        (underlying B S hS X (diagonalComplement B S hS X U n hsep)).1
        ((toSpaces B S hS X).map (diagonalComplementι B S hS X U n hsep)).hom) =
      diagonalComplementPoints B S hS X U n :=
  range_pointsMap_ι_openSubspaceOfPoints B S hS (diagonalComplementPoints B S hS X U n)

/-- No two factors agree at a point of `W`. -/
theorem mem_diagonalComplementPoints_pointsMap_diagonalComplementι
    (U : SpacesEtale B S hS X) (n : ℕ) (hsep : IsSeparated B S hS U.1.hom.hom)
    (y : points B S hS (underlying B S hS X (diagonalComplement B S hS X U n hsep)).1) :
    pointsMap B S hS (underlying B S hS X (diagonalComplement B S hS X U n hsep)).1
        ((toSpaces B S hS X).map (diagonalComplementι B S hS X U n hsep)).hom y ∈
      diagonalComplementPoints B S hS X U n := by
  rw [← range_pointsMap_diagonalComplementι B S hS X U n hsep]
  exact ⟨y, rfl⟩

end SpacesEtale

end AlgebraicGeometry.Space

end
