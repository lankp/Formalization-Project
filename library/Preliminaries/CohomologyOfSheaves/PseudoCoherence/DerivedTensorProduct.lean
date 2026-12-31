/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/PseudoCoherence/DerivedTensorProduct.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOfSheaves.KFlat.OnARingedSpace
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.TensorProduct
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Defs
public import Preliminaries.CohomologyOnSites.DerivedTensor.BoundedAbove
public import Preliminaries.CohomologyOnSites.DerivedTensor.OnARingedSite
public import Preliminaries.CohomologyOnSites.DerivedTensor.ResolutionBySumsOfExtensionsByZero
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.AdjointAndProducts
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.InverseLimit
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.Locality
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Preliminaries.MoreOnAlgebra.Homology.PseudoCoherent
import Preliminaries.CohomologyOfSheaves.DerivedPullback.RestrictionToAnOpen
import Preliminaries.CohomologyOfSheaves.KFlatAndDerivedPullback.StrictlyPerfectIsKFlat
import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Basic
import Preliminaries.CohomologyOfSheaves.PseudoCoherence.HomologyMap
import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Triangle
import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.TensorProduct
import Preliminaries.DerivedCategories.DerivedCategory.TriangleApproximation

/-!
# Pseudo-coherence of the derived tensor product on a ringed space

The derived tensor product of two pseudo-coherent objects of the derived category of a ringed space
is pseudo-coherent.

## Main results

* `AlgebraicGeometry.RingedSpace.isPseudoCoherent_derivedTensorProduct`: the statement above.

## References

* [Stacks Project, Tag 09J3](https://stacks.math.columbia.edu/tag/09J3)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits StrictlyPerfect TopologicalSpace

namespace AlgebraicGeometry.RingedSpace

universe v₁ u₁ w₁ u

section Approximation

variable {A : Type u₁} [Category.{v₁} A] [Abelian A] [HasDerivedCategory.{w₁} A]
  {Y Z W : DerivedCategory A}

/-- A morphism of the derived category is an approximation in degree `m` if it is an isomorphism on
cohomology above `m` and an epimorphism in degree `m`. -/
private def IsApproximation (φ : Y ⟶ Z) (m : ℤ) : Prop :=
  (∀ j : ℤ, m < j → IsIso ((DerivedCategory.homologyFunctor A j).map φ)) ∧
    Epi ((DerivedCategory.homologyFunctor A m).map φ)

/-- An approximation in degree `m` is one in every higher degree. -/
private theorem IsApproximation.mono {φ : Y ⟶ Z} {m n : ℤ} (h : IsApproximation φ m)
    (hmn : m ≤ n) : IsApproximation φ n :=
  ⟨fun j hj ↦ h.1 j (hmn.trans_lt hj), DerivedCategory.epi_homologyMap_of_le φ m n hmn h.1 h.2⟩

/-- An isomorphism is an approximation in every degree. -/
private theorem isApproximation_of_iso (e : Y ≅ Z) (m : ℤ) : IsApproximation e.hom m :=
  ⟨fun _ _ ↦ inferInstance, inferInstance⟩

/-- The composite of two approximations in degree `m` is one. -/
private theorem IsApproximation.comp {φ : Y ⟶ Z} {ψ : Z ⟶ W} {m : ℤ} (hφ : IsApproximation φ m)
    (hψ : IsApproximation ψ m) : IsApproximation (φ ≫ ψ) m := by
  refine ⟨fun j hj ↦ ?_, ?_⟩ <;> rw [Functor.map_comp]
  · have := hφ.1 j hj
    have := hψ.1 j hj
    infer_instance
  · have := hφ.2
    have := hψ.2
    exact epi_comp _ _

/-- The source of an approximation in degree `n ≤ a` lies in `D^{≤ a}` if the target does. -/
private theorem IsApproximation.isLE {φ : Y ⟶ Z} {n a : ℤ} (h : IsApproximation φ n) (hna : n ≤ a)
    (hZ : Z.IsLE a) : Y.IsLE a := by
  rw [DerivedCategory.isLE_iff]
  intro j hj
  have := h.1 j (hna.trans_lt hj)
  exact (DerivedCategory.isZero_of_isLE Z a j hj).of_iso
    (asIso ((DerivedCategory.homologyFunctor _ j).map φ))

/-- A morphism of complexes which is an isomorphism on cohomology above `m` and an epimorphism in
degree `m` is an approximation in degree `m` in the derived category. -/
private theorem isApproximation_Q_map {K L : CochainComplex A ℤ} (α : K ⟶ L) (m : ℤ)
    (hα : (∀ j : ℤ, m < j → IsIso (HomologicalComplex.homologyMap α j)) ∧
      Epi (HomologicalComplex.homologyMap α m)) :
    IsApproximation (DerivedCategory.Q.map α) m :=
  ⟨fun j hj ↦ (DerivedCategory.isIso_homologyFunctor_map_Q_map_iff α j).2 (hα.1 j hj),
    (DerivedCategory.epi_homologyFunctor_map_Q_map_iff α m).2 hα.2⟩

end Approximation

attribute [local instance] HasDerivedCategory.standard

/-- Let `φ : P ⟶ A` be an approximation in degree `n ≤ a` and `ψ : Q ⟶ B` one in degree `m`, where
`A` lies in `D^{≤ a}` and `B` in `D^{≤ b}`. Then `φ ⊗ ψ` is an approximation in degree
`max (m + a) (n + b)`. -/
private theorem isApproximation_tensor (Y : RingedSpace.{u, u})
    (T : DCAG.DerivedTensor.RingedSite.DerivedTensorProduct Y.sheaf)
    {P Q A B : DerivedCategory (DCAG.DerivedTensor.RingedSite.Modules Y.sheaf)}
    {φ : P ⟶ A} {ψ : Q ⟶ B} {n m a b : ℤ} (hφ : IsApproximation φ n) (hψ : IsApproximation ψ m)
    (hna : n ≤ a) (hA : A.IsLE a) (hB : B.IsLE b) :
    IsApproximation ((T.tensor.obj P).map ψ ≫ (T.tensor.flip.obj B).map φ)
      (max (m + a) (n + b)) := by
  have hP := hφ.isLE hna hA
  let : (T.tensor.obj P).CommShift ℤ := T.commShift_right P
  have : (T.tensor.obj P).IsTriangulated := T.exact_right P
  let : (T.tensor.flip.obj B).CommShift ℤ := T.commShift_left B
  have : (T.tensor.flip.obj B).IsTriangulated := T.exact_left B
  have h₁ : IsApproximation ((T.tensor.obj P).map ψ) (m + a) :=
    DerivedCategory.approximation_of_isLE_functor (T.tensor.obj P) a (fun Z c _ ↦ add_comm a c ▸
      DCAG.DerivedTensor.RingedSite.isLE_derivedTensorProduct Y.sheaf T P Z a c) ψ m hψ.1 hψ.2
  have h₂ : IsApproximation ((T.tensor.flip.obj B).map φ) (n + b) :=
    DerivedCategory.approximation_of_isLE_functor (T.tensor.flip.obj B) b (fun Z c _ ↦
      DCAG.DerivedTensor.RingedSite.isLE_derivedTensorProduct Y.sheaf T Z B c b) φ n hφ.1 hφ.2
  exact (h₁.mono (le_max_left _ _)).comp (h₂.mono (le_max_right _ _))

variable (X : RingedSpace.{u, u})

/-- The restriction of `A` to `W` lies in `D^{≤ a}(O_W)`. The modules on `W` are written as in the
derived tensor product. -/
private def RestrictIsLE (A : CochainComplex (KFlatDerivedPullback.Modules X) ℤ)
    (W : Opens X.carrier) (a : ℤ) : Prop :=
  (DerivedCategory.Q.obj (restrictComplex A W :
    CochainComplex (DCAG.DerivedTensor.RingedSite.Modules
      (X.restrict W.isOpenEmbedding).sheaf) ℤ)).IsLE a

/-- If a complex with no terms above `c` maps to `A|_W` by an isomorphism on cohomology above `0`,
then `A|_W` lies in `D^{≤ max 0 c}`. -/
private theorem restrictIsLE_of_isIso_homologyMap
    (A : CochainComplex (KFlatDerivedPullback.Modules X) ℤ) (W : Opens X.carrier) (c : ℤ)
    (P : CochainComplex (OXMod.{u, u} (X.restrict W.isOpenEmbedding)) ℤ)
    (hP : ∀ j : ℤ, c < j → IsZero (P.X j)) (α : P ⟶ restrictComplex A W)
    (hα : ∀ j : ℤ, 0 < j → IsIso (HomologicalComplex.homologyMap α j)) :
    RestrictIsLE X A W (max 0 c) :=
  DerivedCategory.isLE_Q_obj_of_homologyMap_approximation 0 c hP α hα

/-- A `0`-pseudo-coherent complex is locally bounded above in the derived category. -/
private theorem exists_restrictIsLE (A : CochainComplex (KFlatDerivedPullback.Modules X) ℤ)
    (hA : IsPseudoCoherentComplexFrom (X := X) A 0) (x : X.carrier) :
    ∃ U : Opens X.carrier, x ∈ U ∧ ∃ a : ℤ, ∀ W ≤ U, RestrictIsLE X A W a := by
  obtain ⟨U, hxU, P, hP, α, hα, hα₀⟩ := hA x
  obtain ⟨c, hc⟩ := hP.exists_forall_gt_isZero
  exact ⟨U, hxU, max 0 c, fun W hW ↦ restrictIsLE_of_isIso_homologyMap X A W c _
    (fun j hj ↦ (restrictModulesOfLE X hW).map_isZero (hc j hj)) _
    (isIso_and_epi_homologyMap_map_comp (restrictModulesOfLE X hW) α
      (restrictComplexOfLEIso X hW A) 0 hα hα₀).1⟩

/-- The total tensor complex of two complexes of `O_X`-modules, as a complex of `O_X`-modules in the
form used for strictly perfect complexes. -/
private def tensorTotal (X : RingedSpace.{u, u}) (P Q : CochainComplex (OXMod.{u, u} X) ℤ) :
    CochainComplex (OXMod.{u, u} X) ℤ :=
  ((DCAG.SheafOfModules.Tensor.tensorComplex X.sheaf).obj P).obj Q

/-- Let `A` and `B` be K-flat complexes with `A|_W ∈ D^{≤ a}` and `B|_W ∈ D^{≤ b}`. Approximations
`P ⟶ A|_W` in degree `n ≤ a` and `Q ⟶ B|_W` in degree `m` by strictly perfect complexes give a
morphism from the total tensor complex of `P` and `Q` to the restriction of that of `A` and `B`,
which is an approximation in degree `max (m + a) (n + b)`. -/
private theorem exists_isApproximation_tensorComplex
    (A B : CochainComplex (KFlatDerivedPullback.Modules X) ℤ)
    (hAk : DCAG.SheafOfModules.KFlat X.sheaf A) (hBk : DCAG.SheafOfModules.KFlat X.sheaf B)
    (W : Opens X.carrier) {n m a b : ℤ} (hna : n ≤ a) (ha : RestrictIsLE X A W a)
    (hb : RestrictIsLE X B W b)
    {P Q : CochainComplex (OXMod.{u, u} (X.restrict W.isOpenEmbedding)) ℤ}
    (hP : IsStrictlyPerfect P) (hQ : IsStrictlyPerfect Q)
    (α : P ⟶ restrictComplex A W) (β : Q ⟶ restrictComplex B W)
    (hα : (∀ j : ℤ, n < j → IsIso (HomologicalComplex.homologyMap α j)) ∧
      Epi (HomologicalComplex.homologyMap α n))
    (hβ : (∀ j : ℤ, m < j → IsIso (HomologicalComplex.homologyMap β j)) ∧
      Epi (HomologicalComplex.homologyMap β m)) :
    ∃ δ : DerivedCategory.Q.obj (tensorTotal (X.restrict W.isOpenEmbedding) P Q) ⟶
        DerivedCategory.Q.obj (restrictComplex (tensorTotal X A B) W),
      IsApproximation δ (max (m + a) (n + b)) := by
  let T := DCAG.DerivedTensor.RingedSite.canonicalDerivedTensorProduct
    (X.restrict W.isOpenEmbedding).sheaf
  have h := isApproximation_tensor _ T (isApproximation_Q_map α n hα)
    (isApproximation_Q_map β m hβ) hna ha hb
  exact ⟨_, ((isApproximation_of_iso (T.comparison P Q
    (KFlatDerivedPullback.kFlat_of_isStrictlyPerfect _ hP)
    (KFlatDerivedPullback.kFlat_of_isStrictlyPerfect _ hQ)).symm _).comp h).comp
    (isApproximation_of_iso (DCAG.Cohomology.RestrictionTensor.derivedTensorRestrictIsoOfKFlat
      X W T A B hAk hBk).symm _)⟩

/-- There is a morphism in the derived category from a strictly perfect complex on `U` to the
restriction of the total tensor complex of `A` and `B` which is an approximation in degree `q`. -/
private def HasTensorApproximation (A B : CochainComplex (OXMod.{u, u} X) ℤ) (q : ℤ)
    (U : Opens X.carrier) : Prop :=
  ∃ S : CochainComplex (OXMod.{u, u} (X.restrict U.isOpenEmbedding)) ℤ, IsStrictlyPerfect S ∧
    ∃ δ : DerivedCategory.Q.obj S ⟶ DerivedCategory.Q.obj (restrictComplex (tensorTotal X A B) U),
      IsApproximation δ q

/-- The total tensor complex of two pseudo-coherent K-flat complexes locally has an approximation in
every degree. -/
private theorem exists_hasTensorApproximation
    (A B : CochainComplex (KFlatDerivedPullback.Modules X) ℤ)
    (hAk : DCAG.SheafOfModules.KFlat X.sheaf A) (hBk : DCAG.SheafOfModules.KFlat X.sheaf B)
    (hA : IsPseudoCoherentComplex (X := X) A) (hB : IsPseudoCoherentComplex (X := X) B)
    (q : ℤ) (x : X.carrier) :
    ∃ U : Opens X.carrier, x ∈ U ∧ HasTensorApproximation X A B q U := by
  obtain ⟨U₀, hxU₀, a, ha⟩ := exists_restrictIsLE X A (hA 0) x
  obtain ⟨V₀, hxV₀, b, hb⟩ := exists_restrictIsLE X B (hB 0) x
  obtain ⟨U₁, hxU₁, P, hP, α, hα, hα₀⟩ := hA (min (q - b) a) x
  obtain ⟨V₁, hxV₁, Q, hQ, β, hβ, hβ₀⟩ := hB (q - a) x
  let W := U₀ ⊓ U₁ ⊓ (V₀ ⊓ V₁)
  obtain ⟨P', hP', α', hα'⟩ := exists_restricted_approximation
    (show W ≤ U₁ from inf_le_left.trans inf_le_right) A _ P hP α hα hα₀
  obtain ⟨Q', hQ', β', hβ'⟩ := exists_restricted_approximation
    (show W ≤ V₁ from inf_le_right.trans inf_le_right) B _ Q hQ β hβ hβ₀
  obtain ⟨δ, hδ⟩ := exists_isApproximation_tensorComplex X A B hAk hBk W (min_le_right _ _)
    (ha W (inf_le_left.trans inf_le_left)) (hb W (inf_le_right.trans inf_le_left)) hP' hQ' α' β'
    hα' hβ'
  exact ⟨W, ⟨⟨hxU₀, hxU₁⟩, hxV₀, hxV₁⟩, _, isStrictlyPerfect_tensorComplex _ P' Q' hP' hQ', δ,
    hδ.mono (max_le (sub_add_cancel q a).le
      (le_sub_iff_add_le.1 (min_le_left (q - b) a)))⟩

/-- Every object of `D(O_X)` is represented by a K-flat complex. -/
private theorem exists_kFlat_iso (K : DerivedCategory (KFlatDerivedPullback.Modules X)) :
    ∃ A : CochainComplex (KFlatDerivedPullback.Modules X) ℤ,
      DCAG.SheafOfModules.KFlat X.sheaf A ∧ Nonempty (DerivedCategory.Q.obj A ≅ K) := by
  obtain ⟨A, f, hA, -, hf, -⟩ :=
    KFlatDerivedPullback.exists_kFlatResolution X (DerivedCategory.Q.objPreimage K)
  have := (DerivedCategory.isIso_Q_map_iff_quasiIso _ f).2 hf
  exact ⟨A, hA, ⟨asIso (DerivedCategory.Q.map f) ≪≫ DerivedCategory.Q.objObjPreimageIso K⟩⟩

/-- The derived tensor product of two pseudo-coherent objects of `D(O_X)` is pseudo-coherent. -/
@[stacks 09J3 "part (2)"]
theorem isPseudoCoherent_derivedTensorProduct
    (T : DCAG.DerivedTensor.RingedSite.DerivedTensorProduct X.sheaf)
    (K L : DerivedCategory (KFlatDerivedPullback.Modules X))
    (hK : IsPseudoCoherent (X := X) K) (hL : IsPseudoCoherent (X := X) L) :
    IsPseudoCoherent (X := X) ((T.tensor.obj K).obj L) := by
  obtain ⟨A, hAk, ⟨eA⟩⟩ := exists_kFlat_iso X K
  obtain ⟨B, hBk, ⟨eB⟩⟩ := exists_kFlat_iso X L
  have hA : IsPseudoCoherentComplex (X := X) A := fun q ↦
    isPseudoCoherentComplexFrom_of_iso K q (hK.isPseudoCoherentFrom q) A eA
  have hB : IsPseudoCoherentComplex (X := X) B := fun q ↦
    isPseudoCoherentComplexFrom_of_iso L q (hL.isPseudoCoherentFrom q) B eB
  have e : DerivedCategory.Q.obj
      (((DCAG.SheafOfModules.Tensor.tensorComplex X.sheaf).obj A).obj B) ≅
      (T.tensor.obj K).obj L :=
    (T.comparison A B hAk hBk).symm ≪≫ (T.tensor.mapIso eA).app _ ≪≫ (T.tensor.obj K).mapIso eB
  exact (isPseudoCoherent_iff_forall (X := X) _).2 fun q ↦
    isPseudoCoherentFrom_of_local_derived_approximation (X := X) _ q _ e
      (exists_hasTensorApproximation X A B hAk hBk hA hB q)

end AlgebraicGeometry.RingedSpace

end
