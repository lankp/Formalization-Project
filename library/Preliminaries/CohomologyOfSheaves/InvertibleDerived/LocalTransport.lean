/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/InvertibleDerivedLocalTransport.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOfSheaves.InternalHom.RealizationComparison
public import Preliminaries.CohomologyOfSheaves.InvertibleDerived.LocalIdempotents
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.RestrictModulesMonoidalSheafTensor
import Preliminaries.CohomologyOfSheaves.InvertibleDerived.ClauseThree
import Preliminaries.CohomologyOfSheaves.InvertibleDerived.FactorUnit
import Preliminaries.MoreOnAlgebra.DerivedCategory.Monoidal.InvertibleRingKunneth

/-!
# Local splittings on an open subspace

Let $U$ be an open subspace of a ringed space $X$.  A local splitting of the restrictions to $U$ of
two complexes on $X$ is a local splitting of the complexes on $X$.

## Main definitions

* `DCAG.Cohomology.InvertibleDerived.LocalSplitting.transport`: this splitting on $X$.

## References

* [Stacks Project, Tag 0FPG](https://stacks.math.columbia.edu/tag/0FPG)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
open StrictlyPerfect DCAG.SheafOfModules.DerivedMonoidal

universe u

namespace DCAG.Cohomology.InvertibleDerived

variable {X : RingedSpace.{u, u}} (U : Opens X.carrier)

/-- A statement on all open subsets of $V \subseteq U$, as open subsets of $X$, holds if it holds
for the images of the open subsets of the ringed space $U$ in $V$. -/
theorem forall_le_image {V : Opens (X.restrict U.isOpenEmbedding).carrier}
    {P : ∀ W : Opens X.carrier, W ≤ U.isOpenEmbedding.functor.obj V → Prop}
    (h : ∀ (W : Opens (X.restrict U.isOpenEmbedding).carrier) (hW : W ≤ V),
      P (U.isOpenEmbedding.functor.obj W) (U.isOpenEmbedding.functor.monotone hW))
    (W : Opens X.carrier) (hW : W ≤ U.isOpenEmbedding.functor.obj V) : P W hW := by
  have hWU : W ≤ U := hW.trans (isOpenMap_functor_obj_le U V)
  let W' : Opens (X.restrict U.isOpenEmbedding).carrier :=
    ⟨Subtype.val ⁻¹' (W : Set X.carrier), W.isOpen.preimage continuous_subtype_val⟩
  have hW'W : U.isOpenEmbedding.functor.obj W' = W := by
    ext z
    refine ⟨?_, fun hz ↦ ⟨⟨z, hWU hz⟩, hz, rfl⟩⟩
    rintro ⟨v, hv, rfl⟩
    exact hv
  have hle : W' ≤ V := by
    intro v hv
    obtain ⟨v', hv', hvv'⟩ := hW hv
    exact (Subtype.ext hvv' : v' = v) ▸ hv'
  have := h W' hle
  clear_value W'
  subst hW'W
  exact this

variable {U}

/-- $a m = \theta^{-1}(a\, \theta(m))$ for an isomorphism $\theta$ of $\mathcal O_Y$-modules. -/
private theorem smul_eq_inv_smul_hom {Y : RingedSpace.{u, u}} {F H : Mod Y.sheaf} (θ : F ≅ H)
    {W : Opens Y.carrier} (a : Y.presheaf.obj (op W)) (m : F.val.obj (op W)) :
    ringSec (U := op W) a • m =
      θ.inv.val.app (op W) (ringSec (U := op W) a • θ.hom.val.app (op W) m) := by
  have hm := congrArg (fun g : F ⟶ F ↦ g.val.app (op W) m) θ.hom_inv_id
  have hl := (θ.inv.val.app (op W)).hom.map_smul (ringSec (U := op W) a) (θ.hom.val.app (op W) m)
  exact (congrArg (fun z : F.val.obj (op W) ↦ ringSec (U := op W) a • z) hm).symm.trans hl.symm

/-- If a section $s$ of $\mathcal O_V$ acts on $H \cong G|_U$ as $1$ or as $0$, then so it does on
$G$. -/
theorem smul_transport {G : Mod X.sheaf} {H : Mod (X.restrict U.isOpenEmbedding).sheaf}
    (θ : (X.restrictModules U).obj G ≅ H) {V : Opens (X.restrict U.isOpenEmbedding).carrier}
    (s : (X.restrict U.isOpenEmbedding).presheaf.obj (op V)) (p : Prop) [Decidable p]
    (hs : ∀ {W : Opens (X.restrict U.isOpenEmbedding).carrier} (hW : W ≤ V)
      (m : H.val.obj (op W)), ringSec (U := op W) (resLE hW s) • m = if p then m else 0)
    {W : Opens X.carrier} (hW : W ≤ U.isOpenEmbedding.functor.obj V) (m : G.val.obj (op W)) :
    ringSec (U := op W) (resLE (X := X) hW s) • m = if p then m else 0 := by
  refine forall_le_image U (P := fun W hW ↦ ∀ m : G.val.obj (op W),
    ringSec (U := op W) (resLE (X := X) hW s) • m = if p then m else 0) (fun W' hW' m ↦ ?_) W hW m
  refine (smul_eq_inv_smul_hom θ (resLE hW' s) m).trans ?_
  rw [hs hW']
  split_ifs
  · exact congrArg (fun g : (X.restrictModules U).obj G ⟶ (X.restrictModules U).obj G ↦
      g.val.app (op W') m) θ.hom_inv_id
  · exact map_zero _

/-- If only the section $0$ acts as $0$ on all $H_k \cong G_k|_U$, then so it is for the $G_k$. -/
theorem faithful_transport {G : ℤ → Mod X.sheaf}
    {H : ℤ → Mod (X.restrict U.isOpenEmbedding).sheaf}
    (θ : ∀ k, (X.restrictModules U).obj (G k) ≅ H k)
    {V : Opens (X.restrict U.isOpenEmbedding).carrier}
    (hH : ∀ {W : Opens (X.restrict U.isOpenEmbedding).carrier} (_ : W ≤ V)
      (t : (X.restrict U.isOpenEmbedding).presheaf.obj (op W)),
      (∀ (k : ℤ) {W' : Opens (X.restrict U.isOpenEmbedding).carrier} (hW' : W' ≤ W)
        (m : (H k).val.obj (op W')), ringSec (U := op W') (resLE hW' t) • m = 0) → t = 0)
    {W : Opens X.carrier} (hW : W ≤ U.isOpenEmbedding.functor.obj V) (t : X.presheaf.obj (op W))
    (ht : ∀ (k : ℤ) {W' : Opens X.carrier} (hW' : W' ≤ W) (m : (G k).val.obj (op W')),
      ringSec (U := op W') (resLE hW' t) • m = 0) : t = 0 := by
  refine forall_le_image U (P := fun W _ ↦ ∀ t : X.presheaf.obj (op W),
    (∀ (k : ℤ) {W' : Opens X.carrier} (hW' : W' ≤ W) (m : (G k).val.obj (op W')),
      ringSec (U := op W') (resLE hW' t) • m = 0) → t = 0) (fun W₀ hW₀ t ht ↦ ?_) W hW t ht
  refine hH hW₀ t fun k W' hW' m ↦ ?_
  refine (smul_eq_inv_smul_hom (θ k).symm (resLE hW' t) m).trans ?_
  exact (congrArg _ (ht k (U.isOpenEmbedding.functor.monotone hW') _)).trans (map_zero _)

variable (U) in
/-- The restriction to $U$ of a global section of $\mathcal O_X$, as a global section of
$\mathcal O_U$. It is reducible, being `globalRes`. -/
abbrev resOpen (e : X.presheaf.obj (op ⊤)) :
    (X.restrict U.isOpenEmbedding).presheaf.obj (op ⊤) :=
  globalRes e (U.isOpenEmbedding.functor.obj ⊤)

/-- The restriction to $U$ of multiplication by $e$ is multiplication by $e|_U$. -/
theorem restrictModules_map_smulHom (e : X.presheaf.obj (op ⊤)) (G : Mod X.sheaf) :
    (X.restrictModules U).map (smulHom e G) =
      smulHom (resOpen U e)
        ((X.restrictModules U).obj G : Mod (X.restrict U.isOpenEmbedding).sheaf) := by
  refine _root_.SheafOfModules.hom_ext (_root_.PresheafOfModules.hom_ext fun W ↦
    ModuleCat.hom_ext (LinearMap.ext
      fun (m : G.val.obj (op (U.isOpenEmbedding.functor.obj W.unop))) => ?_))
  exact congrArg (fun a : X.presheaf.obj (op (U.isOpenEmbedding.functor.obj W.unop)) =>
    ringSec (U := op (U.isOpenEmbedding.functor.obj W.unop)) a • m)
    (map_globalRes e (homOfLE (U.isOpenEmbedding.functor.monotone le_top)).op).symm

variable (U) in
/-- $\mathcal O_X|_U \cong \mathcal O_U$. -/
def restrictUnitIso :
    ((X.restrictModules U).obj (SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf
      X.sheaf)) : Mod (X.restrict U.isOpenEmbedding).sheaf) ≅
      SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf
        (X.restrict U.isOpenEmbedding).sheaf) :=
  (@Functor.Monoidal.εIso _ _ (SheafOfModules.monoidalCategorySheafTensor X.sheaf) _ _
    (SheafOfModules.monoidalCategorySheafTensor (X.restrict U.isOpenEmbedding).sheaf)
    (DCAG.Cohomology.ClosedSupportPerfect.restrictModulesRing X U)
    (DCAG.Cohomology.LeftDualPerfect.restrictModulesRingMonoidalSheafTensor X U)).symm

/-- Let $T|_U \cong T'$ and $e$ an idempotent of $\Gamma(X, \mathcal O_X)$. If $T'|_V$ is isomorphic
to the restriction of $e|_U \mathcal O_U$, then $T|_V$ is isomorphic to that of $e \mathcal O_X$. -/
theorem pairing_transport {T : Mod X.sheaf} {T' : Mod (X.restrict U.isOpenEmbedding).sheaf}
    (θ : (X.restrictModules U).obj T ≅ T') {V : Opens (X.restrict U.isOpenEmbedding).carrier}
    {e : X.presheaf.obj (op ⊤)} (he : IsIdempotentElem e)
    (A : Nonempty ((RingedSpace.restrictModules (X.restrict U.isOpenEmbedding) V).obj T' ≅
      (RingedSpace.restrictModules (X.restrict U.isOpenEmbedding) V).obj
        (splitObj (C := Mod (X.restrict U.isOpenEmbedding).sheaf)
          (smulHom (resOpen U e) (SheafOfModules.unit _))))) :
    Nonempty ((X.restrictModules (U.isOpenEmbedding.functor.obj V)).obj T ≅
      (X.restrictModules (U.isOpenEmbedding.functor.obj V)).obj
        (splitObj (C := Mod X.sheaf) (smulHom e (SheafOfModules.unit _)))) := by
  obtain ⟨α⟩ := A
  have hp : smulHom e (SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf X.sheaf)) ≫
      smulHom e (SheafOfModules.unit _) = smulHom e (SheafOfModules.unit _) := by
    rw [smulHom_comp, he.eq]
  let σ : (X.restrictModules U).obj
      (splitObj (C := Mod X.sheaf) (smulHom e (SheafOfModules.unit _))) ≅
      splitObj (C := Mod (X.restrict U.isOpenEmbedding).sheaf)
        (smulHom (resOpen U e) (SheafOfModules.unit _)) :=
    mapSplitObjIso (X.restrictModules U) hp ≪≫
      eqToIso (congrArg splitObj (restrictModules_map_smulHom e _)) ≪≫
      DerivedCategory.Invertible.splitObjIsoOfIso (restrictUnitIso U) (smulHom_naturality _ _)
  let D := RingedSpace.CorrespondingOpens.ofSub U V
  exact ⟨(D.tripleRestrictIso.app T).symm ≪≫ D.compare.mapIso
    ((RingedSpace.restrictModules (X.restrict U.isOpenEmbedding) V).mapIso θ ≪≫ α ≪≫
      (RingedSpace.restrictModules (X.restrict U.isOpenEmbedding) V).mapIso σ.symm) ≪≫
    D.tripleRestrictIso.app _⟩

variable (U) in
/-- A local splitting over $V \subseteq U$ of complexes $P$ and $P'$ on $U$ with
$H^k(P) \cong H^k(K)|_U$ and $H^k(P') \cong H^k(K')|_U$ is one of $K$ and $K'$. -/
def LocalSplitting.transport {K K' : CochainComplex (Mod X.sheaf) ℤ}
    {P P' : CochainComplex (Mod (X.restrict U.isOpenEmbedding).sheaf) ℤ}
    (θ : ∀ k, (X.restrictModules U).obj (K.homology k) ≅ P.homology k)
    (θ' : ∀ k, (X.restrictModules U).obj (K'.homology k) ≅ P'.homology k)
    {V : Opens (X.restrict U.isOpenEmbedding).carrier} (A : LocalSplitting P P' V) :
    LocalSplitting K K' (U.isOpenEmbedding.functor.obj V) where
  S := A.S
  f := A.f
  idem := A.idem
  ortho := A.ortho
  eq_zero := A.eq_zero
  sum_eq_one := A.sum_eq_one
  smul n k _ hW m := smul_transport (θ k) (A.f n) (k = n) (fun hW m ↦ A.smul n k hW m) hW m
  smul' n k _ hW m := smul_transport (θ' k) (A.f n) (k = -n) (fun hW m ↦ A.smul' n k hW m) hW m
  faithful hW t ht := faithful_transport θ (fun hW t ht ↦ A.faithful hW t ht) hW t ht
  pairing n e he hres := by
    let := SheafOfModules.monoidalCategorySheafTensor X.sheaf
    let := SheafOfModules.monoidalCategorySheafTensor (X.restrict U.isOpenEmbedding).sheaf
    let μ := @Functor.Monoidal.μIso _ _ (SheafOfModules.monoidalCategorySheafTensor X.sheaf) _ _
      (SheafOfModules.monoidalCategorySheafTensor (X.restrict U.isOpenEmbedding).sheaf)
      (DCAG.Cohomology.ClosedSupportPerfect.restrictModulesRing X U)
      (DCAG.Cohomology.LeftDualPerfect.restrictModulesRingMonoidalSheafTensor X U)
      (K.homology n) (K'.homology (-n))
    exact pairing_transport (μ.symm ≪≫ @MonoidalCategory.tensorIso
      (Mod (X.restrict U.isOpenEmbedding).sheaf) _
      (SheafOfModules.monoidalCategorySheafTensor (X.restrict U.isOpenEmbedding).sheaf)
      _ _ _ _ (θ n) (θ' (-n))) he
      (A.pairing n (resOpen U e) (he.map (X.presheaf.map _).hom) fun hW ↦
        (map_globalRes e _).trans (hres (U.isOpenEmbedding.functor.monotone hW)))

end DCAG.Cohomology.InvertibleDerived

end
