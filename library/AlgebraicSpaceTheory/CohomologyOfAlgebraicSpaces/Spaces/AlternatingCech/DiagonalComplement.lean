/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/AlternatingCech/DiagonalComplement.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.GroupTheory.Perm.Sign
public import Preliminaries.Tags.StacksAttribute
public import Mathlib.Algebra.Homology.Single
public import Mathlib.CategoryTheory.Sites.Abelian
public import Preliminaries.MoreOnAlgebra.Spaces.AlternatingCech.ExteriorPower
public import Mathlib.Algebra.Category.Grp.ZModuleEquivalence
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
public import Mathlib.Algebra.Ring.ULift
public import Mathlib.CategoryTheory.Monoidal.Braided.Transport
public import Mathlib.CategoryTheory.Monoidal.Closed.Transport
public import Mathlib.CategoryTheory.Monoidal.FunctorCategory
public import Mathlib.CategoryTheory.Sites.Monoidal
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.Algebra.Category.Grp.Adjunctions
public import Mathlib.Algebra.Category.Grp.Colimits
public import Mathlib.Algebra.Group.ULift
public import Mathlib.CategoryTheory.Sites.ConstantSheaf
public import Mathlib.CategoryTheory.Sites.Limits
public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.CategoryTheory.Sites.Pullback
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.BigEtaleSite
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.CoproductAlgebraic
public import SchemeTheory.Descent.SurjectiveEtaleDescent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionQC
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartBridge
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleCharts
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.FlatFieldCover
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.QuotientAlgebraic
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SheafCoproduct
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ClopenPointSetDecomposition
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionPoints
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SpacesEtaleZeroLocus
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Topologies.SpacesEtaleLocalization
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Topologies.SpacesEtaleStructureSheaf
public import Mathlib.CategoryTheory.Sites.Sheafification

/-!
# The complement of the diagonals in a self-product on the spaces-étale site

Let `f : U → X` be an étale and separated morphism of algebraic spaces over a scheme `S`.  For
`n ≥ 0` the `n`-fold self-product `U^n = U ×_X ⋯ ×_X U` is an object of the spaces-étale site
of `X`, the symmetric group `S_n` acts on it over `X` by permuting the factors, and the
complement `W` of all the diagonals is an open and closed subspace of `U^n` on which that
action is free.  With `n = p + 1` this is the space `W_p` of Stacks 0726, and the `(p+1)`-st
exterior power `K^p` of the extension by zero of `ℤ` from `U` receives a canonical map from the
sign twist `ℤ(sign)` of `W_p`, whence a map from `Hom(K^p, ℱ)` to the `S_{p+1}`-anti-invariant
sections of `ℱ` over `W_p`, functorially in `ℱ`.

## Main definitions

* `CategoryTheory.Limits.permProd` permutes the factors of an `n`-fold self-product in any
  category, and `CategoryTheory.Limits.permProdAut` is the resulting action of the symmetric
  group by automorphisms.
* `AlgebraicGeometry.Space.SpacesEtale.selfProd` is `U^n`, the `n`-fold self-product of an
  object of the spaces-étale site of `X`, and
  `AlgebraicGeometry.Space.SpacesEtale.prodTwo` is `U ×_X U`, with its diagonal
  `AlgebraicGeometry.Space.SpacesEtale.diagTwo` and the pairs of projections
  `AlgebraicGeometry.Space.SpacesEtale.projPair` of `U^n` onto it.
* `AlgebraicGeometry.Space.SpacesEtale.collisionPoints` is the locus in `U^n` where two
  prescribed factors agree and
  `AlgebraicGeometry.Space.SpacesEtale.diagonalComplementPoints` the complement of all of
  them.
* `AlgebraicGeometry.Space.SpacesEtale.diagonalComplement` is `W`, that complement read as an
  object of the spaces-étale site of `X`, with inclusion
  `AlgebraicGeometry.Space.SpacesEtale.diagonalComplementι` and the universal property
  `AlgebraicGeometry.Space.SpacesEtale.diagonalComplementLift`.
* `AlgebraicGeometry.Space.SpacesEtale.diagonalComplementAut` is the action of the symmetric
  group on `W` by permuting the factors.
* `AlgebraicGeometry.Space.SpacesEtale.signTwist` is the twist `ℤ(sign)` of the integers by the
  sign character of that action, and
  `AlgebraicGeometry.Space.SpacesEtale.signTwistToKoszul` is its canonical map to `K^p`.
* `AlgebraicGeometry.Space.SpacesEtale.koszulHomToSignSections` is the resulting map from
  `Hom(K^p, ℱ)` to the `S_{p+1}`-anti-invariant sections of `ℱ` over `W_p`.

## Main results

* `AlgebraicGeometry.Space.SpacesEtale.isOpen_diagonalComplementPoints` and
  `AlgebraicGeometry.Space.SpacesEtale.isClosed_diagonalComplementPoints`: `W` is open and
  closed in `U^n`, the first clause using separatedness of `f` and the second its étaleness.

## Implementation notes

The spaces-étale site has a final object and fibre products, hence all finite limits; its
final object is the identity of `X`, so products in it are fibre products over `X`, which is
what makes `AlgebraicGeometry.Space.SpacesEtale.selfProd` the self-product over `X` of the
source and makes the action of the symmetric group on it an action over `X`.

The locus where the factors of index `i` and `j` of `U^n` agree is defined as the preimage,
under the pair of projections `U^n ⟶ U ×_X U`, of the point set of the diagonal of `U ×_X U`.
That point set is open because every morphism of the spaces-étale site is étale, hence open on
points, and closed because `f` is separated: separatedness is by definition the statement that
the relative diagonal is a closed immersion, and a closed immersion has closed point set.  The
complement of the finitely many loci is therefore open and closed, and an open subspace of an
object of the site is again an object of the site.

Freeness of the action is stated in the shape it has on a site: a morphism `φ : V ⟶ W` fixed
by `σ` forces `σ = 1` unless the empty sieve covers `V`.  That escape is necessary — over an
object with no points, which the empty family covers, every group fixes every morphism — and
it is the clause `CategoryTheory.IsTorsorObject.eq_one_of_comp_act` of the site-theoretic
notion of a torsor.

The canonical map `ℤ(sign) ⟶ K^p` sends the class of a morphism `φ : V ⟶ W_p` to the wedge of
its `p + 1` components `V ⟶ U`; the relations imposed by the sign character are killed because
permuting the factors of `U^{p+1}` permutes those components and the wedge is alternating.
Stacks 0726 asserts moreover that the induced map from `Hom(K^p, ℱ)` to the anti-invariant
sections of `ℱ` over `W_p` is *bijective*, which is a computation on the stalks at the
geometric points of `X` and is not proved here; only the map and its functoriality in `ℱ` are.

Surjectivity of `f`, which Stacks 0726 also assumes, is not used here: it is what makes the
Koszul complex a resolution, not what makes `W` a space with a free action.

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

set_option synthInstance.maxHeartbeats 400000 in
-- instance search for `HasPullbacks` of presheaves on the big fppf site exceeds the default
/-- Pullbacks of presheaves on the big fppf site over `S` (instance search times out
without this shortcut). -/
instance hasPullbacks_presheaf_diagonalComplement :
    HasPullbacks ((BigFppfOver B S hS)ᵒᵖ ⥤ Type u) := inferInstance

instance (priority := high) hasPullback_presheaf_diagonalComplement
    {X Y Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : X ⟶ Z) (g : Y ⟶ Z) :
    HasLimit (cospan f g) :=
  HasLimitsOfShape.has_limit _

/-- The image of a closed set of points under an isomorphism of presheaves on the big fppf
site of `S` is closed: an isomorphism induces a bijection on points whose inverse is
continuous. -/
theorem isClosed_image_pointsMap_of_iso {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (e : F ≅ G)
    {Z : Set (points B S hS F)} (hZ : IsClosed Z) :
    IsClosed (pointsMap B S hS F e.hom '' Z) := by
  have h₁ : Function.LeftInverse (pointsMap B S hS G e.inv) (pointsMap B S hS F e.hom) :=
    fun x => by rw [← pointsMap_comp_apply, e.hom_inv_id, pointsMap_id, id_eq]
  have h₂ : Function.RightInverse (pointsMap B S hS G e.inv) (pointsMap B S hS F e.hom) :=
    fun x => by rw [← pointsMap_comp_apply, e.inv_hom_id, pointsMap_id, id_eq]
  rw [Set.image_eq_preimage_of_inverse h₁ h₂]
  exact hZ.preimage (continuous_pointsMap B S hS e.inv)

/-- A morphism of presheaves on the big fppf site of `S` all of whose points land in a set `T`
of points of its target has image inside the subfunctor that `T` cuts out. -/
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

/-- The spaces-étale site of `X` has finite limits: it has a final object and fibre
products. -/
instance hasFiniteLimits : HasFiniteLimits (SpacesEtale B S hS X) :=
  hasFiniteLimits_of_hasTerminal_and_pullbacks

/-- The compatibility of a morphism of the spaces-étale site of `X` with the structure
morphisms, read on presheaves. -/
theorem hom_toSpaces_map_comp_structure {V U : SpacesEtale B S hS X} (f : V ⟶ U) :
    ((toSpaces B S hS X).map f).hom ≫ U.1.hom.hom = V.1.hom.hom :=
  congrArg (fun k : underlying B S hS X V ⟶ X => k.hom)
    (toSpaces_map_comp_structure B S hS X f)

/-- The presheaf morphism underlying a composite of morphisms of the spaces-étale site of `X`
is the composite of the presheaf morphisms. -/
theorem hom_toSpaces_map_comp {V W Z : SpacesEtale B S hS X} (f : V ⟶ W) (g : W ⟶ Z) :
    ((toSpaces B S hS X).map (f ≫ g)).hom =
      ((toSpaces B S hS X).map f).hom ≫ ((toSpaces B S hS X).map g).hom := by
  rw [CategoryTheory.Functor.map_comp]
  simp

/-- The morphism of algebraic spaces underlying the unique morphism to the final object of the
spaces-étale site of `X` is the structure morphism: the final object is the identity of `X`. -/
theorem toSpaces_map_to_final (U : SpacesEtale B S hS X) (t : U ⟶ final B S hS X) :
    (toSpaces B S hS X).map t = U.1.hom :=
  (Category.comp_id _).symm.trans (Over.w ((inclusion B S hS X).map t))

/-- The `n`-fold self-product `U^n = U ×_X ⋯ ×_X U` of an object of the spaces-étale site of
`X`: products in that site are fibre products over `X`, because the identity of `X` is its
final object. -/
abbrev selfProd (U : SpacesEtale B S hS X) (n : ℕ) : SpacesEtale B S hS X :=
  ∏ᶜ fun _ : Fin n => U

/-- The fibre square `U ×_X U` of an object of the spaces-étale site of `X`, as the fibre
product over the final object of that site. -/
abbrev prodTwo (U : SpacesEtale B S hS X) : SpacesEtale B S hS X :=
  pullback (toFinal B S hS U) (toFinal B S hS U)

/-- The diagonal `U ⟶ U ×_X U`. -/
def diagTwo (U : SpacesEtale B S hS X) : U ⟶ prodTwo B S hS X U :=
  pullback.lift (𝟙 U) (𝟙 U) rfl

/-- The diagonal followed by the first projection of `U ×_X U` is the identity. -/
@[simp]
theorem diagTwo_comp_fst (U : SpacesEtale B S hS X) :
    diagTwo B S hS X U ≫ pullback.fst (toFinal B S hS U) (toFinal B S hS U) = 𝟙 U :=
  pullback.lift_fst _ _ _

/-- The diagonal followed by the second projection of `U ×_X U` is the identity. -/
@[simp]
theorem diagTwo_comp_snd (U : SpacesEtale B S hS X) :
    diagTwo B S hS X U ≫ pullback.snd (toFinal B S hS U) (toFinal B S hS U) = 𝟙 U :=
  pullback.lift_snd _ _ _

/-- The pair of projections `(π i, π j) : U^n ⟶ U ×_X U` onto the factors of index `i` and
`j`. -/
def projPair (U : SpacesEtale B S hS X) (n : ℕ) (i j : Fin n) :
    selfProd B S hS X U n ⟶ prodTwo B S hS X U :=
  pullback.lift (Pi.π (fun _ : Fin n => U) i) (Pi.π (fun _ : Fin n => U) j)
    ((final_isTerminal B S hS X).hom_ext _ _)

/-- The first component of `projPair U n i j` is the projection onto the factor of index `i`. -/
@[simp]
theorem projPair_comp_fst (U : SpacesEtale B S hS X) (n : ℕ) (i j : Fin n) :
    projPair B S hS X U n i j ≫ pullback.fst (toFinal B S hS U) (toFinal B S hS U) =
      Pi.π (fun _ : Fin n => U) i :=
  pullback.lift_fst _ _ _

/-- The second component of `projPair U n i j` is the projection onto the factor of index `j`. -/
@[simp]
theorem projPair_comp_snd (U : SpacesEtale B S hS X) (n : ℕ) (i j : Fin n) :
    projPair B S hS X U n i j ≫ pullback.snd (toFinal B S hS U) (toFinal B S hS U) =
      Pi.π (fun _ : Fin n => U) j :=
  pullback.lift_snd _ _ _

/-! ### The point set of the diagonal of `U ×_X U` -/

/-- The fibre square `U ×_X U` of an object of the spaces-étale site of `X`, as the chosen
fibre product of algebraic spaces over `S`. -/
abbrev fibreSquare (U : SpacesEtale B S hS X) : AlgebraicSpaces B S hS :=
  AlgebraicSpaces.fiberProduct B S hS U.1.hom U.1.hom

/-- The relative diagonal of the structure morphism of an object of the spaces-étale site of
`X`, read as a morphism of algebraic spaces over `S` into the chosen fibre square. -/
def diagMk (U : SpacesEtale B S hS X) :
    underlying B S hS X U ⟶ fibreSquare B S hS X U :=
  ObjectProperty.homMk (pullback.diagonal U.1.hom.hom)

/-- The relative diagonal followed by the first projection of the fibre square is the
identity. -/
@[simp]
theorem diagMk_comp_fst (U : SpacesEtale B S hS X) :
    diagMk B S hS X U ≫ (ObjectProperty.homMk (pullback.fst U.1.hom.hom U.1.hom.hom) :
      fibreSquare B S hS X U ⟶ underlying B S hS X U) = 𝟙 _ :=
  ObjectProperty.hom_ext _ (pullback.diagonal_fst U.1.hom.hom)

/-- The relative diagonal followed by the second projection of the fibre square is the
identity. -/
@[simp]
theorem diagMk_comp_snd (U : SpacesEtale B S hS X) :
    diagMk B S hS X U ≫ (ObjectProperty.homMk (pullback.snd U.1.hom.hom U.1.hom.hom) :
      fibreSquare B S hS X U ⟶ underlying B S hS X U) = 𝟙 _ :=
  ObjectProperty.hom_ext _ (pullback.diagonal_snd U.1.hom.hom)

/-- The algebraic space underlying `U ×_X U` is the fibre product over `X` of the algebraic
space underlying `U` with itself: the inclusion of the spaces-étale site of `X` into the slice
over `X` and the forgetful functor of that slice both preserve fibre products, and the final
object of the site is the identity of `X`. -/
theorem isPullback_toSpaces_prodTwo (U : SpacesEtale B S hS X) :
    IsPullback ((toSpaces B S hS X).map
        (pullback.fst (toFinal B S hS U) (toFinal B S hS U)))
      ((toSpaces B S hS X).map (pullback.snd (toFinal B S hS U) (toFinal B S hS U)))
      U.1.hom U.1.hom := by
  have h := (IsPullback.of_hasPullback (toFinal B S hS U)
    (toFinal B S hS U)).map (toSpaces B S hS X)
  rw [toSpaces_map_to_final] at h
  exact h

/-- The comparison isomorphism between the chosen fibre square of the structure morphism of
`U` and the algebraic space underlying `U ×_X U`. -/
abbrev fibreSquareIso (U : SpacesEtale B S hS X) :
    fibreSquare B S hS X U ≅ underlying B S hS X (prodTwo B S hS X U) :=
  (AlgebraicSpaces.isPullback_fiberProduct B S hS U.1.hom U.1.hom).isoIsPullback
    _ _ (isPullback_toSpaces_prodTwo B S hS X U)

/-- The diagonal of `U ×_X U` is the relative diagonal of the structure morphism of `U`,
transported along the comparison isomorphism of the two fibre squares. -/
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

/-- **Stacks 06CR and 05W1 on points.** The point set of the diagonal of `U ×_X U` is open:
the diagonal is a morphism of the spaces-étale site of `X`, hence étale, hence open on
points. -/
theorem isOpen_range_pointsMap_diagTwo (U : SpacesEtale B S hS X) :
    IsOpen (Set.range (pointsMap B S hS (underlying B S hS X U).1
      ((toSpaces B S hS X).map (diagTwo B S hS X U)).hom)) := by
  rw [← Set.image_univ]
  exact isOpenMap_pointsMap_of_isEtale B S hS _ (underlying B S hS X U).2
    (underlying B S hS X (prodTwo B S hS X U)).2
    (isEtale_toSpaces_map B S hS X (diagTwo B S hS X U)) _ isOpen_univ

/-- The point set of the diagonal of `U ×_X U` is closed when the structure morphism of `U` is
separated: separatedness is the statement that the relative diagonal is a closed immersion, and
a closed immersion has closed point set by Stacks 04CD. -/
theorem isClosed_range_pointsMap_diagTwo (U : SpacesEtale B S hS X)
    (hsep : IsSeparated B S hS U.1.hom.hom) :
    IsClosed (Set.range (pointsMap B S hS (underlying B S hS X U).1
      ((toSpaces B S hS X).map (diagTwo B S hS X U)).hom)) := by
  have hcl := isClosed_range_pointsMap_of_isClosedImmersion B S hS (fibreSquare B S hS X U).2
    (pullback.diagonal U.1.hom.hom) hsep
  have hcomp : ((toSpaces B S hS X).map (diagTwo B S hS X U)).hom =
      pullback.diagonal U.1.hom.hom ≫ (fibreSquareIso B S hS X U).hom.hom :=
    congrArg (fun k => k.hom) (toSpaces_map_diagTwo B S hS X U)
  have h1 : pointsMap B S hS (underlying B S hS X U).1
        ((toSpaces B S hS X).map (diagTwo B S hS X U)).hom =
      pointsMap B S hS (fibreSquare B S hS X U).1 (fibreSquareIso B S hS X U).hom.hom ∘
        pointsMap B S hS (underlying B S hS X U).1 (pullback.diagonal U.1.hom.hom) :=
    (congrArg (fun k => pointsMap B S hS (underlying B S hS X U).1 k) hcomp).trans
      (pointsMap_comp B S hS (underlying B S hS X U).1 (pullback.diagonal U.1.hom.hom)
        (fibreSquareIso B S hS X U).hom.hom)
  rw [h1, Set.range_comp]
  exact isClosed_image_pointsMap_of_iso B S hS
    ((ObjectProperty.ι (IsAlgebraicSpace B S hS)).mapIso (fibreSquareIso B S hS X U)) hcl

/-! ### The complement of the diagonals -/

/-- The locus in `U^n` where the factors of index `i` and `j` agree: the preimage, under the
pair of projections to `U ×_X U`, of the point set of the diagonal. -/
def collisionPoints (U : SpacesEtale B S hS X) (n : ℕ) (i j : Fin n) :
    Set (points B S hS (underlying B S hS X (selfProd B S hS X U n)).1) :=
  pointsMap B S hS (underlying B S hS X (selfProd B S hS X U n)).1
      ((toSpaces B S hS X).map (projPair B S hS X U n i j)).hom ⁻¹'
    Set.range (pointsMap B S hS (underlying B S hS X U).1
      ((toSpaces B S hS X).map (diagTwo B S hS X U)).hom)

/-- The locus where two prescribed factors of `U^n` agree is open. -/
theorem isOpen_collisionPoints (U : SpacesEtale B S hS X) (n : ℕ) (i j : Fin n) :
    IsOpen (collisionPoints B S hS X U n i j) :=
  (isOpen_range_pointsMap_diagTwo B S hS X U).preimage (continuous_pointsMap B S hS _)

/-- The locus where two prescribed factors of `U^n` agree is closed when the structure
morphism of `U` is separated. -/
theorem isClosed_collisionPoints (U : SpacesEtale B S hS X) (n : ℕ)
    (hsep : IsSeparated B S hS U.1.hom.hom) (i j : Fin n) :
    IsClosed (collisionPoints B S hS X U n i j) :=
  (isClosed_range_pointsMap_diagTwo B S hS X U hsep).preimage (continuous_pointsMap B S hS _)

/-- The points of `U^n` avoiding all the diagonals: those at which no two factors of distinct
indices agree. -/
def diagonalComplementPoints (U : SpacesEtale B S hS X) (n : ℕ) :
    Set (points B S hS (underlying B S hS X (selfProd B S hS X U n)).1) :=
  ⋂ p : {p : Fin n × Fin n // p.1 ≠ p.2}, (collisionPoints B S hS X U n p.1.1 p.1.2)ᶜ

/-- A point of `U^n` avoids all the diagonals exactly when it avoids the locus where the
factors of index `i` and `j` agree for every pair of distinct indices. -/
theorem mem_diagonalComplementPoints_iff (U : SpacesEtale B S hS X) (n : ℕ)
    (x : points B S hS (underlying B S hS X (selfProd B S hS X U n)).1) :
    x ∈ diagonalComplementPoints B S hS X U n ↔
      ∀ i j : Fin n, i ≠ j → x ∉ collisionPoints B S hS X U n i j := by
  simp only [diagonalComplementPoints, Set.mem_iInter, Set.mem_compl_iff]
  exact ⟨fun h i j hij => h ⟨(i, j), hij⟩, fun h p => h p.1.1 p.1.2 p.2⟩

/-- The complement of all the diagonals in `U^n` is open when the structure morphism of `U` is
separated: it is the intersection of the complements of finitely many closed loci. -/
theorem isOpen_diagonalComplementPoints (U : SpacesEtale B S hS X) (n : ℕ)
    (hsep : IsSeparated B S hS U.1.hom.hom) :
    IsOpen (diagonalComplementPoints B S hS X U n) :=
  isOpen_iInter_of_finite fun p =>
    (isClosed_collisionPoints B S hS X U n hsep p.1.1 p.1.2).isOpen_compl

/-- The complement of all the diagonals in `U^n` is closed: it is the intersection of the
complements of open loci. -/
theorem isClosed_diagonalComplementPoints (U : SpacesEtale B S hS X) (n : ℕ) :
    IsClosed (diagonalComplementPoints B S hS X U n) :=
  isClosed_iInter fun p => (isOpen_collisionPoints B S hS X U n p.1.1 p.1.2).isClosed_compl

/-- The complement of all the diagonals in `U^n`, as an open subspace of the algebraic space
underlying `U^n`. -/
def diagonalComplementSubspace (U : SpacesEtale B S hS X) (n : ℕ)
    (hsep : IsSeparated B S hS U.1.hom.hom) :
    {W : Subfunctor (underlying B S hS X (selfProd B S hS X U n)).1 //
      IsOpenSubspace B S hS W} :=
  ⟨openSubspaceOfPoints B S hS (underlying B S hS X (selfProd B S hS X U n)).1
      (diagonalComplementPoints B S hS X U n),
    isOpenSubspace_openSubspaceOfPoints B S hS
      (underlying B S hS X (selfProd B S hS X U n)).2 _
      (isOpen_diagonalComplementPoints B S hS X U n hsep)⟩

/-- **Stacks 0726.** The space `W = U ×_X ⋯ ×_X U ∖ (all diagonals)` with `n` factors, as an
object of the spaces-étale site of `X`: the complement of the diagonals is an open subspace of
`U^n`, and an open subspace of an object of the site is again one. -/
@[stacks 0726 "the space W_p"]
def diagonalComplement (U : SpacesEtale B S hS X) (n : ℕ)
    (hsep : IsSeparated B S hS U.1.hom.hom) : SpacesEtale B S hS X :=
  openSubspaceObject B S hS X (selfProd B S hS X U n)
    (diagonalComplementSubspace B S hS X U n hsep)

/-- The inclusion of `W` into `U^n`. -/
def diagonalComplementι (U : SpacesEtale B S hS X) (n : ℕ)
    (hsep : IsSeparated B S hS U.1.hom.hom) :
    diagonalComplement B S hS X U n hsep ⟶ selfProd B S hS X U n :=
  openSubspaceInclusion B S hS X (selfProd B S hS X U n)
    (diagonalComplementSubspace B S hS X U n hsep)

/-- The point set of `W` is the complement of all the diagonals in `U^n`. -/
theorem range_pointsMap_diagonalComplementι (U : SpacesEtale B S hS X) (n : ℕ)
    (hsep : IsSeparated B S hS U.1.hom.hom) :
    Set.range (pointsMap B S hS
        (underlying B S hS X (diagonalComplement B S hS X U n hsep)).1
        ((toSpaces B S hS X).map (diagonalComplementι B S hS X U n hsep)).hom) =
      diagonalComplementPoints B S hS X U n :=
  range_pointsMap_ι_openSubspaceOfPoints B S hS (diagonalComplementPoints B S hS X U n)

/-- Every point of `W` avoids all the diagonals of `U^n`. -/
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
