/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/TwistedSheaf/PushforwardTwist.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import SchemeTheory.Varieties.CurveTensorEulerUnit.Symmetry
public import SchemeTheory.Varieties.Curve.Defs
public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.QuasiCoherentExtension
public import SchemeTheory.PropertiesOfSchemes.AmpleTransport.Basic
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.FreeOnAffineOpen
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.BaseChange
public import SchemeTheory.Divisors.SchemeTheoreticSupport.Basic
public import SchemeTheory.Divisors.RegularSectionExistence
public import SchemeTheory.ConstructionsOfSchemes.FiniteLocallyFree.Rank
public import Preliminaries.SitesAndSheaves.Localization.LowerShriekCoproductSheaf
public import Preliminaries.SitesAndSheaves.CoverLifting
public import Preliminaries.SitesAndSheaves.Continuous
public import Preliminaries.MoreOnAlgebra.DerivedCategory.LocallySmall
public import Preliminaries.DerivedCategories.DerivedCategory.Products
public import Preliminaries.CohomologyOnSites.HypercohomologyEdge.EdgeMorphismOnARingedSite
public import Mathlib.CategoryTheory.ConnectedComponents
public import Preliminaries.SheavesOnSpaces.ClosedImmersion.Abelian
public import SchemeTheory.CohomologyOfSchemes.ClosedImmersionEuler.Basic
public import SchemeTheory.CohomologyOfSchemes.CoherentDevissage.Support
public import SchemeTheory.PropertiesOfSchemes.PullbackInvertible.Basic
public import SchemeTheory.Varieties.TwistedSheaf.Dimension

/-!
# Twists of a pushforward along a closed immersion

Let `i : Z ⟶ X` be a closed immersion, `𝒢` a sheaf of modules on `Z` and `𝓛ⱼ` invertible sheaves on
`X`.

## Main definitions

* `Scheme.Modules.pullbackTensorPowerIntIso`: `f^*(𝓛^{⊗ n}) ≅ (f^*𝓛)^{⊗ n}` for integers `n`.
* `pushforwardTwistedSheafIso`: the twist of `i_* 𝒢` is the pushforward of the twist of `𝒢` by the
  `i^* 𝓛ⱼ`.
* `suppPushforwardHomeomorph`: the supports of `𝒢` and `i_* 𝒢` are homeomorphic.

## Main results

* `Homeomorph.isNowhereDense_image_iff`: nowhere density is a homeomorphism invariant.
* `SheafOfModules.isInvertible_pullback`: the pullback of an invertible sheaf of modules is
  invertible, at the `DCAG.SheafOfModules.IsInvertible` spelling.
* `topologicalKrullDim_supp_pushforward_of_isClosedImmersion` and
  `natDimSupp_pushforward_of_isClosedImmersion`: the dimension of the support is unchanged.
* `isNowhereDense_preimage_val_supp_pushforward_iff`: nowhere density of `Supp 𝒢₁` inside
  `Supp 𝒢` is unchanged by `i_*`.
* `eulerCharacteristic_twistedSheaf_pushforward_of_isClosedImmersion`:
  `χ(X, (i_*𝒩) ⊗ 𝓜^{⊗ n}) = χ(Z, 𝒩 ⊗ (i^*𝓜)^{⊗ n})`. This is the form the inductive step of
  Tag 0BEM consumes: the fold above composed with
  `AlgebraicGeometry.eulerCharacteristic_pushforward_of_isClosedImmersion`.

## The regular meromorphic section downstairs

`AlgebraicGeometry.exists_differenceSequences_of_supp_eq_univ`, which supplies the two
difference sequences on the subscheme, takes a meromorphic section and its regularity as
*explicit arguments*; and the invertible sheaf there is `i^*𝓛`, not `𝓛`. Both are available:

* `AlgebraicGeometry.exists_isCoherent_pushforward_iso_of_hasNoEmbeddedAssociatedPoints`
  (Tag 02OM) returns `HasNoEmbeddedPoints (annihilatorIdeal F).subscheme` as its *first*
  conjunct, and a closed subscheme of a locally Noetherian scheme is locally Noetherian, so
  [Stacks, Tag 02OZ] case (3)
  (`AlgebraicGeometry.exists_isRegularMeromorphicSection_of_hasNoEmbeddedPoints`) applies there
  verbatim;
* `i^*𝓛` is invertible by `AlgebraicGeometry.SheafOfModules.isInvertible_pullback` above.

`exists_isRegularMeromorphicSection_pullback_subscheme_annihilatorIdeal` is the two put together.
Nothing further is owed on that route.

## Implementation notes

`SheafOfModules.isInvertible_pullback` below is not an instance: an instance whose subject is
`(Scheme.Modules.pullback f).obj L` with `f` free is a search hazard. Consumers bind it with `have`.

**Why the equivalence of the native right-tensor functor is applied, not synthesized.**
`AlgebraicGeometry.Scheme.Modules` is a `def` for `SheafOfModules X.ringCatSheaf`, while
`DCAG.SheafOfModules.TensorPower.isEquivalence_tensorRightFunctor` is stated for
`SheafOfModules (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO)`. The two are
  definitionally equal, but instance
search is syntactic and does not cross the gap: `inferInstance` for
`((DCAG.SheafOfModules.Tensor.sheafTensor X.sheaf).flip.obj L).IsEquivalence` fails even with the
invertibility of `L` in scope, whereas the
same instance *applied* —
`DCAG.SheafOfModules.TensorPower.isEquivalence_tensorRightFunctor X.presheaf X.ringCatSheaf.2 L` —
is
accepted, which is the documented behaviour that an application crosses a spelling gap where an
instance binder does not. `Full` and `Faithful` are then taken off it by projection and are local
instances, which is all `CategoryTheory.Functor.preimageIso` needs.

**Why the integer comparison is `Nonempty`-then-`.some`.** `Int.induction_on` eliminates into
`Prop`, so the two-sided induction is run on `Nonempty (… ≅ …)` and the isomorphism is extracted
afterwards. A `Int.rec` recursion producing the isomorphism directly would have to transport
across `((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1` and `Int.negSucc k = -((k + 1 : ℕ) : ℤ)` at every step,
by `DCAG.SheafOfModules.TensorPower.tensorPowerReindex` on both sides; running the induction in
`Prop` removes all of it, at the cost of `Classical.choice`. Nothing
downstream needs an equation for the comparison — it is consumed only as data, inside
`AlgebraicGeometry.twistListIso`.

**No new fold.** `AlgebraicGeometry.twistList` of
`library/SchemeTheory/Varieties/TwistedSheaf/Basic.lean` is the fold the statements below
induct over, and `AlgebraicGeometry.twistedSheaf F L n` is `twistList L n (List.finRange r) F` on
the nose, so `pushforwardTwistedSheafIso` is `pushforwardTwistListIso` at
`List.finRange r` with no comparison in between.

**The support statements are in term mode on purpose.**
`SheafOfModules.mem_supp_iff_nontrivial_stalk` has the sheaf of rings implicit, so
`rw [SheafOfModules.mem_supp_iff_nontrivial_stalk]` against a goal mentioning `X.Modules` fails
with *"the target expression is not type-correct under the `implicit` transparency level"* —
in all three directions of `supp_pushforward_of_isClosedImmersion`. Applying the
iff to its sheaf argument and composing with `Iff.trans` forms no motive and goes through.

**No attribute is attached.** [Stacks, Tag 01E8] is the projection formula, whose
closed-immersion case is
`DCAG.AffineProjectionFormula.closedImmersionProjectionFormulaIso`; nothing here states a
clause of it, the fold being a statement about the iterated tensor product of
`AlgebraicGeometry.twistedSheaf`, which is this repository's definition and not the source's
notation. [Stacks, Tag 01CD] is already attached where it is proved, and
`Scheme.Modules.pullbackTensorPowerIntIso` is not a clause of [Stacks, Tag 01CU] either — that
tag's clauses are about the tensor powers on one scheme. The support statements are not the
statement of a tag.

## References

* [Stacks Project, Tag 0BEM](https://stacks.math.columbia.edu/tag/0BEM)
* [Stacks Project, Tag 01CD](https://stacks.math.columbia.edu/tag/01CD)
* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)
* [Stacks Project, Tag 01E8](https://stacks.math.columbia.edu/tag/01E8)
* [Stacks Project, Tag 02OM](https://stacks.math.columbia.edu/tag/02OM)
-/

@[expose] public noncomputable section

open CategoryTheory Topology TopologicalSpace

universe u

/-- Nowhere density is a homeomorphism invariant. -/
theorem Homeomorph.isNowhereDense_image_iff {A B : Type*} [TopologicalSpace A]
    [TopologicalSpace B] (e : A ≃ₜ B) (s : Set A) :
    IsNowhereDense (e '' s) ↔ IsNowhereDense s := by
  unfold IsNowhereDense
  rw [← e.image_closure, ← e.image_interior, Set.image_eq_empty]

namespace AlgebraicGeometry

open DCAG.SheafOfModules.Invertible

/-! ### Cancelling a tensor factor, and the integer tensor powers of a pullback -/

/-- Tensoring on the right by an invertible sheaf of modules reflects isomorphisms. -/
def SheafOfModules.cancelTensorRightIso {X : Scheme.{u}} (A : X.Modules)
    [hA : DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 A] {M N : X.Modules}
    (e : ((DCAG.SheafOfModules.Tensor.sheafTensor
          ⟨X.presheaf, Presheaf.isSheaf_of_isSheaf_comp _ X.presheaf
            (forget₂ CommRingCat RingCat) X.ringCatSheaf.2⟩).obj M).obj A ≅
      ((DCAG.SheafOfModules.Tensor.sheafTensor
          ⟨X.presheaf, Presheaf.isSheaf_of_isSheaf_comp _ X.presheaf
            (forget₂ CommRingCat RingCat) X.ringCatSheaf.2⟩).obj N).obj A) :
    M ≅ N :=
  have hE : ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.sheaf).flip.obj
      A).IsEquivalence :=
    DCAG.SheafOfModules.TensorPower.isEquivalence_tensorRightFunctor X.presheaf X.ringCatSheaf.2 A
  have := hE.full
  have := hE.faithful
  ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.sheaf).flip.obj A).preimageIso
    (X := M) (Y := N) e

/-- The pullback of an invertible sheaf of modules is invertible. -/
theorem SheafOfModules.isInvertible_pullback {X Y : Scheme.{u}} (f : X ⟶ Y) (L : Y.Modules)
    [hL : DCAG.SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 L] :
    DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2
      ((Scheme.Modules.pullback f).obj L) :=
  have _ : DCAG.SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 L := hL
  (DCAG.Modules.isInvertible_pullback f L)

namespace Scheme.Modules

variable {X Y : Scheme.{u}} (f : X ⟶ Y) (L : Y.Modules)
  [DCAG.SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 L]
  [DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2
    ((Scheme.Modules.pullback f).obj L)]

/-- The isomorphism `f^*(𝓛^{⊗ n}) ≅ (f^*𝓛)^{⊗ n}` for `n = 0`. -/
def pullbackTensorPowerZeroIso :
    (Scheme.Modules.pullback f).obj
      (DCAG.SheafOfModules.TensorPower.tensorPower Y.presheaf Y.ringCatSheaf.2 L 0) ≅
      DCAG.SheafOfModules.TensorPower.tensorPower X.presheaf X.ringCatSheaf.2
        ((Scheme.Modules.pullback f).obj L) 0 :=
  AlgebraicGeometry.Scheme.Modules.pullbackUnitIso f

/-- The isomorphism `f^*(𝓛^{⊗ n}) ≅ (f^*𝓛)^{⊗ n}` for `n + 1`, given that for the integer `n`. -/
def pullbackTensorPowerSuccStep (n : ℤ)
    (φ : (Scheme.Modules.pullback f).obj
      (DCAG.SheafOfModules.TensorPower.tensorPower Y.presheaf Y.ringCatSheaf.2 L n) ≅
      DCAG.SheafOfModules.TensorPower.tensorPower X.presheaf X.ringCatSheaf.2
        ((Scheme.Modules.pullback f).obj L) n) :
    (Scheme.Modules.pullback f).obj
      (DCAG.SheafOfModules.TensorPower.tensorPower Y.presheaf Y.ringCatSheaf.2 L (n + 1)) ≅
      DCAG.SheafOfModules.TensorPower.tensorPower X.presheaf X.ringCatSheaf.2
        ((Scheme.Modules.pullback f).obj L) (n + 1) :=
  (Scheme.Modules.pullback f).mapIso
      (DCAG.SheafOfModules.TensorPower.tensorPowerSuccIso Y.presheaf Y.ringCatSheaf.2 L n).symm ≪≫
    DCAG.AlgebraicGeometry.ModuleLimits.pullbackTensorIso f _ L ≪≫
    ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.sheaf).flip.obj
      ((Scheme.Modules.pullback f).obj L)).mapIso φ ≪≫
    DCAG.SheafOfModules.TensorPower.tensorPowerSuccIso X.presheaf X.ringCatSheaf.2
      ((Scheme.Modules.pullback f).obj L) n

/-- The isomorphism `f^*(𝓛^{⊗ n}) ≅ (f^*𝓛)^{⊗ n}` for the integer `n`, given that for `n + 1`. -/
def pullbackTensorPowerPredStep (n : ℤ)
    (φ : (Scheme.Modules.pullback f).obj
      (DCAG.SheafOfModules.TensorPower.tensorPower Y.presheaf Y.ringCatSheaf.2 L (n + 1)) ≅
      DCAG.SheafOfModules.TensorPower.tensorPower X.presheaf X.ringCatSheaf.2
        ((Scheme.Modules.pullback f).obj L) (n + 1)) :
    (Scheme.Modules.pullback f).obj
      (DCAG.SheafOfModules.TensorPower.tensorPower Y.presheaf Y.ringCatSheaf.2 L n) ≅
      DCAG.SheafOfModules.TensorPower.tensorPower X.presheaf X.ringCatSheaf.2
        ((Scheme.Modules.pullback f).obj L) n :=
  SheafOfModules.cancelTensorRightIso ((Scheme.Modules.pullback f).obj L)
    ((DCAG.AlgebraicGeometry.ModuleLimits.pullbackTensorIso f
          (DCAG.SheafOfModules.TensorPower.tensorPower Y.presheaf Y.ringCatSheaf.2 L n) L).symm ≪≫
      (Scheme.Modules.pullback f).mapIso
        (DCAG.SheafOfModules.TensorPower.tensorPowerSuccIso Y.presheaf Y.ringCatSheaf.2 L n) ≪≫ φ ≪≫
      (DCAG.SheafOfModules.TensorPower.tensorPowerSuccIso X.presheaf X.ringCatSheaf.2
        ((Scheme.Modules.pullback f).obj L) n).symm)

/-- The pullback of an integer tensor power of an invertible sheaf of modules is that tensor power
of its pullback. -/
theorem nonempty_pullbackTensorPowerIntIso (n : ℤ) :
    Nonempty ((Scheme.Modules.pullback f).obj
        (DCAG.SheafOfModules.TensorPower.tensorPower Y.presheaf Y.ringCatSheaf.2 L n) ≅
      DCAG.SheafOfModules.TensorPower.tensorPower X.presheaf X.ringCatSheaf.2
        ((Scheme.Modules.pullback f).obj L) n) := by
  induction n using Int.induction_on with
  | zero => exact ⟨pullbackTensorPowerZeroIso f L⟩
  | succ k ih => exact ⟨pullbackTensorPowerSuccStep f L (k : ℤ) ih.some⟩
  | pred k ih =>
      have h : (-(k : ℤ) - 1) + 1 = -(k : ℤ) := by ring
      exact ⟨pullbackTensorPowerPredStep f L (-(k : ℤ) - 1)
        ((Scheme.Modules.pullback f).mapIso
            (DCAG.SheafOfModules.TensorPower.tensorPowerReindex Y.presheaf Y.ringCatSheaf.2 L h) ≪≫
              ih.some ≪≫
          DCAG.SheafOfModules.TensorPower.tensorPowerReindex X.presheaf X.ringCatSheaf.2
            ((Scheme.Modules.pullback f).obj L) h.symm)⟩

/-- The isomorphism `f^*(𝓛^{⊗ n}) ≅ (f^*𝓛)^{⊗ n}` for every integer `n`. -/
def pullbackTensorPowerIntIso (n : ℤ) :
    (Scheme.Modules.pullback f).obj
      (DCAG.SheafOfModules.TensorPower.tensorPower Y.presheaf Y.ringCatSheaf.2 L n) ≅
      DCAG.SheafOfModules.TensorPower.tensorPower X.presheaf X.ringCatSheaf.2
        ((Scheme.Modules.pullback f).obj L) n :=
  (nonempty_pullbackTensorPowerIntIso f L n).some

end Scheme.Modules

/-! ### The projection formula folded over the exponent vector -/

section Fold

variable {Z X : Scheme.{u}} {r : ℕ} (i : Z ⟶ X) [IsClosedImmersion i]
  (M : Fin r → X.Modules)
  [∀ j, DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (M j)]
  [∀ j, DCAG.SheafOfModules.IsInvertible Z.presheaf Z.ringCatSheaf.2
    ((Scheme.Modules.pullback i).obj (M j))]

/-- The projection formula for a closed immersion `i` and a list of twisting indices: tensoring
`i_*𝒩` with the `𝓜_j^{⊗ e_j}` is the direct image of `𝒩` tensored with the `(i^*𝓜_j)^{⊗ e_j}`. -/
def pushforwardTwistListIso (e : Fin r → ℤ) :
    ∀ (l : List (Fin r)) (N : Z.Modules),
      twistList M e l ((Scheme.Modules.pushforward i).obj N) ≅
        (Scheme.Modules.pushforward i).obj
          (twistList (fun j ↦ (Scheme.Modules.pullback i).obj (M j)) e l N) := by
  intro l
  induction l with
  | nil => exact fun _ ↦ Iso.refl _
  | cons j t ih =>
    exact fun N ↦
      twistListIso M e t
          (DCAG.AffineProjectionFormula.closedImmersionProjectionFormulaIso i N
              (DCAG.SheafOfModules.TensorPower.tensorPower X.presheaf X.ringCatSheaf.2 (M j) (e j))
                ≪≫
            (Scheme.Modules.pushforward i).mapIso
              (tensorProductIso Z.presheaf Z.ringCatSheaf.2 (Iso.refl N)
                (Scheme.Modules.pullbackTensorPowerIntIso i (M j) (e j)))) ≪≫
        ih _

/-- The twist of a direct image along a closed immersion is the direct image of the twist: `(i_*𝒩) ⊗
𝓜_1^{⊗ n_1} ⊗ ⋯ ≅ i_*(𝒩 ⊗ (i^*𝓜_1)^{⊗ n_1} ⊗ ⋯)`. -/
def pushforwardTwistedSheafIso (N : Z.Modules) (n : Fin r → ℤ) :
    twistedSheaf ((Scheme.Modules.pushforward i).obj N) M n ≅
      (Scheme.Modules.pushforward i).obj
        (twistedSheaf N (fun j ↦ (Scheme.Modules.pullback i).obj (M j)) n) :=
  pushforwardTwistListIso i M n (List.finRange r) N

end Fold

/-! ### The Euler characteristic of a twist of a direct image -/

/-- The Euler characteristic of a twist of a direct image is computed on the closed subscheme: `χ(X,
(i_*𝒩) ⊗ 𝓜_1^{⊗ n_1} ⊗ ⋯) = χ(Z, 𝒩 ⊗ (i^*𝓜_1)^{⊗ n_1} ⊗ ⋯)`. -/
theorem eulerCharacteristic_twistedSheaf_pushforward_of_isClosedImmersion (k : Type u) [Field k]
    {Z X : Scheme.{u}} (i : Z ⟶ X) (f : X ⟶ Spec (.of k)) [IsClosedImmersion i] [IsProper f]
    [IsLocallyNoetherian X] {r : ℕ} (M : Fin r → X.Modules)
    [∀ j, DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (M j)]
    [∀ j, DCAG.SheafOfModules.IsInvertible Z.presheaf Z.ringCatSheaf.2
      ((Scheme.Modules.pullback i).obj (M j))]
    (N : Z.Modules) (n : Fin r → ℤ)
    (hup : (twistedSheaf ((Scheme.Modules.pushforward i).obj N) M n).IsCoherent)
    (hdown : (twistedSheaf N (fun j ↦ (Scheme.Modules.pullback i).obj (M j)) n).IsCoherent) :
    @eulerCharacteristic k _ X f _
        (twistedSheaf ((Scheme.Modules.pushforward i).obj N) M n) hup =
      @eulerCharacteristic k _ Z (i ≫ f) _
        (twistedSheaf N (fun j ↦ (Scheme.Modules.pullback i).obj (M j)) n) hdown := by
  have hpush : ((Scheme.Modules.pushforward i).obj
      (twistedSheaf N (fun j ↦ (Scheme.Modules.pullback i).obj (M j)) n)).IsCoherent :=
    @isCoherent_pushforward_of_isClosedImmersion Z X i _ _ _ hdown
  refine Eq.trans ?_
    (eulerCharacteristic_pushforward_of_isClosedImmersion k i f _ hdown hpush)
  exact @eulerCharacteristic_eq_of_iso k _ X f _ _ _ hup hpush
    (pushforwardTwistedSheafIso i M N n)

/-! ### The support of a direct image along a closed immersion -/

section Support

variable {Z X : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i] (G : Z.Modules)

/-- **The support of `𝒢` and the support of `i_*𝒢` are homeomorphic**, by the restriction of the
closed embedding `i` to the support. -/
def suppPushforwardHomeomorph :
    ↥(SheafOfModules.supp G) ≃ₜ
      ↥(SheafOfModules.supp ((Scheme.Modules.pushforward i).obj G)) :=
  (IsEmbedding.homeomorphImage i.isClosedEmbedding.isEmbedding (SheafOfModules.supp G)).trans
    (Homeomorph.setCongr (supp_pushforward_of_isClosedImmersion i G).symm)

/-- The dimension of the support is unchanged by a direct image along a closed immersion. -/
theorem topologicalKrullDim_supp_pushforward_of_isClosedImmersion :
    topologicalKrullDim (SheafOfModules.supp ((Scheme.Modules.pushforward i).obj G)) =
      topologicalKrullDim (SheafOfModules.supp G) :=
  (IsHomeomorph.topologicalKrullDim_eq _ (suppPushforwardHomeomorph i G).isHomeomorph).symm

/-- The descent measure of [Stacks, Tag 0BEM] is unchanged by a direct image along a closed
immersion: `natDimSupp (i_*𝒢) = natDimSupp 𝒢`. -/
theorem natDimSupp_pushforward_of_isClosedImmersion :
    natDimSupp ((Scheme.Modules.pushforward i).obj G) = natDimSupp G :=
  congrArg (fun d : WithBot ENat ↦ (d.unbotD 0).toNat)
    (topologicalKrullDim_supp_pushforward_of_isClosedImmersion i G)

/-- The homeomorphism of supports carries the part of `Supp 𝒢` lying in `Supp 𝒢₁` to the part of
`Supp (i_*𝒢)` lying in `Supp (i_*𝒢₁)`. Surjectivity uses the injectivity of `i` on points: a
point of `Supp (i_*𝒢)` over `Supp (i_*𝒢₁)` has one preimage, and it lies in both supports. -/
theorem image_preimage_val_supp_pushforward (G₁ : Z.Modules) :
    suppPushforwardHomeomorph i G ''
        ((Subtype.val : ↥(SheafOfModules.supp G) → Z) ⁻¹' SheafOfModules.supp G₁) =
      (Subtype.val : ↥(SheafOfModules.supp ((Scheme.Modules.pushforward i).obj G)) → X) ⁻¹'
        SheafOfModules.supp ((Scheme.Modules.pushforward i).obj G₁) := by
  ext b
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact (mem_supp_pushforward_iff i G₁ (a : Z)).mpr ha
  · intro hb
    obtain ⟨z, hz, hzb⟩ := (supp_pushforward_of_isClosedImmersion i G).subset b.2
    exact ⟨⟨z, hz⟩, (mem_supp_pushforward_iff i G₁ z).mp (hzb ▸ hb), Subtype.ext hzb⟩

/-- The support of a module is nowhere dense in that of another if and only if the same holds for
their direct images along a closed immersion. -/
theorem isNowhereDense_preimage_val_supp_pushforward_iff (G₁ : Z.Modules) :
    IsNowhereDense ((Subtype.val :
          ↥(SheafOfModules.supp ((Scheme.Modules.pushforward i).obj G)) → X) ⁻¹'
        SheafOfModules.supp ((Scheme.Modules.pushforward i).obj G₁)) ↔
      IsNowhereDense ((Subtype.val : ↥(SheafOfModules.supp G) → Z) ⁻¹'
        SheafOfModules.supp G₁) := by
  rw [← image_preimage_val_supp_pushforward i G G₁]
  exact Homeomorph.isNowhereDense_image_iff _ _

end Support

end AlgebraicGeometry

end
