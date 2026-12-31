/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/InvertibleDerivedGlobalSplitting.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOfSheaves.InvertibleDerived.AssocTot
public import Preliminaries.CohomologyOfSheaves.InvertibleDerived.LocalIdempotents
public import Preliminaries.CohomologyOfSheaves.KFlat.OnARingedSpace
public import Preliminaries.MoreOnAlgebra.DerivedCategory.Monoidal.InvertibleRingKunneth
import Preliminaries.CohomologyOfSheaves.InvertibleDerived.FactorUnit
import Preliminaries.CohomologyOfSheaves.InvertibleDerived.GlobalPairing

/-!
# The splitting of the cohomology by a tensor pairing of complexes

Let $(Y, \mathcal O_Y)$ be a ringed space and $E$, $F$ bounded complexes of direct summands of
finite free $\mathcal O_Y$-modules such that $\mathrm{Tot}(E \otimes F)$ is homotopy equivalent to
$\mathcal O_Y[0]$.  Then there are finitely many orthogonal idempotents $f_n$ of $\Gamma(Y, \mathcal
O_Y)$ with sum $1$ such that

* $f_n$ is the identity on $H^n(E)$ and zero on $H^k(E)$ for $k \ne n$;
* $f_n$ is the identity on $H^{-n}(F)$ and zero on $H^k(F)$ for $k \ne -n$;
* a local section of $\mathcal O_Y$ which annihilates every $H^k(E)$ is zero;
* $H^n(E) \otimes H^{-n}(F) \cong f_n \mathcal O_Y$.

## Main results

* `DCAG.Cohomology.InvertibleDerived.exists_sheaf_splitting`: this statement.
* `DCAG.Cohomology.InvertibleDerived.nonempty_localSplitting_top`: the same as a local splitting on
  $Y$.

## References

* [Stacks Project, Tag 0FNT](https://stacks.math.columbia.edu/tag/0FNT)
* [Stacks Project, Tag 0FPF](https://stacks.math.columbia.edu/tag/0FPF)
* [Stacks Project, Tag 0FPG](https://stacks.math.columbia.edu/tag/0FPG)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
open Opposite TopologicalSpace DCAG.SheafOfModules.DerivedMonoidal DCAG.AssociatedSheaf
open StrictlyPerfect DerivedCategory.Invertible

universe u

namespace DCAG.Cohomology.InvertibleDerived

section Ring

variable {R : Type u} [CommRing R]

/-- $\mathrm{Tot}(P \otimes Q) \cong \mathrm{Tot}(Q \otimes P)$, by the signs of the total complexes
and $x \otimes y \mapsto y \otimes x$ on the summands. -/
def tensorFlipIso (P Q : CochainComplex (ModuleCat.{u} R) ℤ) : P ⊗ Q ≅ Q ⊗ P :=
  HomologicalComplex₂.total.mapIso (HomologicalComplex.Hom.isoOfComponents
      (fun p ↦ HomologicalComplex.Hom.isoOfComponents
        (fun q ↦ (TensorProduct.comm R (P.X p) (Q.X q)).toModuleIso)
        (by intros; ext : 1; apply TensorProduct.ext'; intros; rfl))
      (by intros; ext q : 2; apply TensorProduct.ext'; intros; rfl) :
    (((curriedTensor (ModuleCat.{u} R)).mapBifunctorHomologicalComplex
      (ComplexShape.up ℤ) (ComplexShape.up ℤ)).obj P).obj Q ≅
      (((curriedTensor (ModuleCat.{u} R)).flip.mapBifunctorHomologicalComplex
      (ComplexShape.up ℤ) (ComplexShape.up ℤ)).obj P).obj Q) (ComplexShape.up ℤ) ≪≫
    HomologicalComplex.mapBifunctorFlipIso Q P (curriedTensor (ModuleCat.{u} R)) (ComplexShape.up ℤ)

/-- If an ideal $I$ contains all values of linear forms on $M$, then it contains all values of
linear forms on $M \otimes_R N$. -/
theorem mem_ideal_of_tensor (I : Ideal R) (M N : ModuleCat.{u} R)
    (hM : ∀ (φ : M →ₗ[R] R) (x : M), φ x ∈ I) (L : M ⊗ N ⟶ ModuleCat.of R R)
    (z : TensorProduct R M N) :
    L.hom z ∈ I := by
  induction z using TensorProduct.inductionOn with
  | tmul x y => exact hM (L.hom.comp ((TensorProduct.mk R M N).flip y)) x
  | add z z' hz hz' => exact (map_add L.hom z z').symm ▸ I.add_mem hz hz'

end Ring

variable (Y : RingedSpace.{u, u})

/-- The $R$-linear map $R \to \Gamma(Y, \mathcal O_Y)$, $r \mapsto r$. -/
def ringToGamma :
    ModuleCat.of (GlobalRing Y) (GlobalRing Y) ⟶ (gammaF Y).obj (SheafOfModules.unit _) :=
  ModuleCat.ofHom (Y := (gammaF Y).obj (SheafOfModules.unit _))
    { toFun := fun r ↦ r
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun r s ↦ by
        change r * s = (Y.presheaf.map (homOfLE le_top).op).hom r * s
        exact congrArg (· * s) (globalRes_top r).symm }

variable {Y}

/-- If multiplication by the global section $s$ is $1$ or $0$ on $G$, then so it is on the sections
of $G$. -/
theorem smul_of_smulHom_eq {G : Mod Y.sheaf} {s : GlobalRing Y} {p : Prop} [Decidable p]
    (h : smulHom s G = if p then 𝟙 _ else 0) {W : Opens Y.carrier} (hW : W ≤ ⊤)
    (m : G.val.obj (op W)) :
    ringSec (U := op W) (resLE hW s) • m = if p then m else 0 := by
  refine (congrArg (fun φ : G ⟶ G ↦ φ.val.app (op W) m) h).trans ?_
  split_ifs <;> rfl

/-- The global sections of a bounded above complex of direct summands of finite free modules are a
complex of projective modules, bounded above. -/
private theorem gamma_projective_isStrictlyLE
    (G : CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf Y.sheaf)) ℤ)
    (hG : ∀ i, IsDirectSummandOfFiniteFree (G.X i)) (c : ℤ) (hz : ∀ i, c < i → IsZero (G.X i)) :
    (∀ i, Projective ((((gammaF Y).mapHomologicalComplex (ComplexShape.up ℤ)).obj G).X i)) ∧
      CochainComplex.IsStrictlyLE
        (((gammaF Y).mapHomologicalComplex (ComplexShape.up ℤ)).obj G) c :=
  ⟨fun i ↦ (IsProjective.iff_projective ((gammaF Y).obj (G.X i))).mp
      (gamma_finite_projective Y (G.X i) (hG i)).2,
    (CochainComplex.isStrictlyLE_iff _ c).mpr fun i hi ↦ (gammaF Y).map_isZero (hz i hi)⟩

variable (Y) in
/-- **The splitting of the global sections.** Let $R = \Gamma(Y, \mathcal O_Y)$, $P = \Gamma(Y, E)$
and $P' = \Gamma(Y, F)$. There are finitely many orthogonal idempotents $f_n$ of $R$ with sum $1$
such that $f_n$ is the identity on $H^n(P)$ and on $H^{-n}(P')$ and zero on the cohomology in the
other degrees; $P$ and $P'$ are homotopy equivalent to their cohomology, and
$H^n(P) \otimes_R H^{-n}(P') \cong f_n R$. -/
theorem exists_ring_splitting
    (E F : CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf Y.sheaf)) ℤ)
    (hE : ∀ i, IsDirectSummandOfFiniteFree (E.X i)) (hF : ∀ i, IsDirectSummandOfFiniteFree (F.X i))
    (a b a' b' : ℤ) (hEz : ∀ i, (i < a ∨ b < i) → IsZero (E.X i))
    (hFz : ∀ i, (i < a' ∨ b' < i) → IsZero (F.X i))
    (h : HomotopyEquiv (HomologicalComplex.mapBifunctor E F
      (DCAG.SheafOfModules.Tensor.sheafTensor Y.sheaf) (ComplexShape.up ℤ))
      ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj (SheafOfModules.unit _))) :
    let P := ((gammaF Y).mapHomologicalComplex (ComplexShape.up ℤ)).obj E
    let P' := ((gammaF Y).mapHomologicalComplex (ComplexShape.up ℤ)).obj F
    ∃ (S : Finset ℤ) (f : ℤ → GlobalRing Y), (∀ n, IsIdempotentElem (f n)) ∧
      (∀ n m, n ≠ m → f n * f m = 0) ∧ (∀ n ∉ S, f n = 0) ∧ ∑ n ∈ S, f n = 1 ∧
      ActsOnHomology (fun n ↦ scalarNatTrans (f n)) P ∧
      ActsOnHomology (fun n ↦ scalarNatTrans (f (-n))) P' ∧
      Nonempty (HomotopyEquiv P (CochainComplex.zeroDifferentialComplex fun k ↦ P.homology k)) ∧
      Nonempty (HomotopyEquiv P' (CochainComplex.zeroDifferentialComplex fun k ↦ P'.homology k)) ∧
      ∀ n, Nonempty (P.homology n ⊗ P'.homology (-n) ≅
        splitObj ((scalarNatTrans (f n)).app (ModuleCat.of (GlobalRing Y) (GlobalRing Y)))) := by
  intro P P'
  obtain ⟨hPproj, _⟩ := gamma_projective_isStrictlyLE E hE b fun i hi ↦ hEz i (Or.inr hi)
  obtain ⟨hP'proj, _⟩ := gamma_projective_isStrictlyLE F hF b' fun i hi ↦ hFz i (Or.inr hi)
  let hT := gammaTensorHomotopyEquiv Y E F hE hF a b hEz h
  let hT' := (HomotopyEquiv.ofIso (tensorFlipIso P' P)).trans hT
  have hinv := isInvertible_Q_of_homotopyEquiv P P' b b' hPproj hP'proj hT
  have hinv' := isInvertible_Q_of_homotopyEquiv P' P b' b hP'proj hPproj hT'
  obtain ⟨S, f, fidem, fortho, fzero, fsum, fact, fhom⟩ := exists_idempotents_of_isInvertible P hinv
  obtain ⟨S', g, gidem, -, gzero, gsum, gact, ghom⟩ := exists_idempotents_of_isInvertible P' hinv'
  obtain ⟨eZ⟩ := nonempty_homotopyEquiv_zeroDifferential P b hPproj f fidem fact
    (fun k ↦ (fhom k).2)
  obtain ⟨eZ'⟩ := nonempty_homotopyEquiv_zeroDifferential P' b' hP'proj g gidem gact
    (fun k ↦ (ghom k).2)
  let hZZ : HomotopyEquiv (CochainComplex.zeroDifferentialComplex (fun k ↦ P.homology k) ⊗
      CochainComplex.zeroDifferentialComplex (fun k ↦ P'.homology k))
      (𝟙_ (CochainComplex (ModuleCat.{u} (GlobalRing Y)) ℤ)) :=
    (HomologicalComplex.mapBifunctorHomotopyEquiv _ _ eZ.symm eZ'.symm).trans hT
  let Φ := degreeZeroIsoOfHomotopyEquiv _ _ hZZ
  have hgf : ∀ n, g (-n) = f n := eq_neg_of_complete _ _ f g S S' fzero gzero fsum gsum fact gact Φ
  obtain rfl : g = fun n ↦ f (-n) := funext fun n ↦ by rw [← hgf (-n), neg_neg]
  exact ⟨S, f, fidem, fortho, fzero, fsum, fact, gact, ⟨eZ⟩, ⟨eZ'⟩,
    fun n ↦ ⟨tensorIsoSplitObjOfIso _ _ n f fact Φ⟩⟩

variable (Y) in
/-- If $\Gamma(Y, E)$ is homotopy equivalent to the complex $H$ with zero differentials, then
$H^k(E) \cong \mathcal F(H^k)$. -/
def homologyIsoOfZeroDiff (E : CochainComplex (OXMod.{u, u} Y) ℤ)
    (hE : ∀ i, IsDirectSummandOfFiniteFree (E.X i)) (H : ℤ → ModuleCat.{u} (GlobalRing Y))
    (eZ : HomotopyEquiv (((gammaF Y).mapHomologicalComplex (ComplexShape.up ℤ)).obj E)
      (CochainComplex.zeroDifferentialComplex H)) (k : ℤ) :
    E.homology k ≅ (assocR Y).obj (H k) :=
  ((HomotopyEquiv.ofIso (assocGammaIso Y E hE).symm).trans
      ((assocF Y).mapHomotopyEquiv eZ)).toHomologyIso k ≪≫
    homologyIsoXOfDEqZero _ (fun _ _ ↦ (assocF Y).map_zero _ _) k

/-- If $G \cong \mathcal F(N)$ and $r$ is $1$ or $0$ on $N$, then so it is on $G$. -/
theorem smulHom_eq_of_iso {G : Mod Y.sheaf} {N : ModuleCat.{u} (GlobalRing Y)}
    (Θ : G ≅ (assocR Y).obj N) {r : GlobalRing Y} {p : Prop} [Decidable p]
    (h : (scalarNatTrans r).app N = if p then 𝟙 _ else 0) :
    smulHom r G = if p then 𝟙 _ else 0 := by
  have h1 := smulHom_naturality r Θ.hom
  have h2 : smulHom r ((assocR Y).obj N) = if p then 𝟙 _ else 0 := by
    refine (assocF_map_scalarNatTrans Y N r).symm.trans ?_
    rw [h]
    split_ifs
    · exact (assocR Y).map_id _
    · exact (assocR Y).map_zero _ _
  rw [h2] at h1
  rw [← cancel_mono Θ.hom, ← h1]
  split_ifs <;> simp

/-- Equal idempotents have isomorphic images. -/
def splitObjCongr {C : Type*} [Category* C] [Preadditive C] [HasKernels C] {A : C}
    {p q : A ⟶ A} (h : p = q) : splitObj p ≅ splitObj q :=
  eqToIso (congrArg splitObj h)

variable (Y) in
/-- Suppose that $\Gamma(Y, E)$ is homotopy equivalent to the complex $H$ with zero differentials.
If $t \in \mathcal O_Y(W)$ annihilates $H^k(E)(W)$, then $t \cdot \varphi(x)|_W = 0$ for every
linear form $\varphi$ on $H^k$ and $x \in H^k$. -/
theorem mul_globalRes_eq_zero
    (E : CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf Y.sheaf)) ℤ)
    (hE : ∀ i, IsDirectSummandOfFiniteFree (E.X i)) (H : ℤ → ModuleCat.{u} (GlobalRing Y))
    (eZ : HomotopyEquiv (((gammaF Y).mapHomologicalComplex (ComplexShape.up ℤ)).obj E)
      (CochainComplex.zeroDifferentialComplex H)) (k : ℤ) (φ : H k →ₗ[GlobalRing Y] GlobalRing Y)
    (x : H k) {W : Opens Y.carrier} (t : Y.presheaf.obj (op W))
    (ht : ∀ m : (E.homology k).val.obj (op W), ringSec (U := op W) t • m = 0) :
    t * globalRes (φ x) W = 0 := by
  let Θ := homologyIsoOfZeroDiff Y E hE H eZ k
  let φb : (assocR Y).obj (H k) ⟶
      SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf Y.sheaf) :=
    ((assocAdj Y).homEquiv _ _).symm (ModuleCat.ofHom φ ≫ ringToGamma Y)
  let ψ : E.homology k ⟶ SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf Y.sheaf) :=
    Θ.hom ≫ φb
  let y := ((assocAdj Y).unit.app (H k)).hom x
  let σ := Θ.inv.val.app (op ⊤) y
  have h1 : Θ.hom.val.app (op ⊤) σ = y :=
    congrArg (fun g : (assocR Y).obj (H k) ⟶ (assocR Y).obj (H k) ↦ g.val.app (op ⊤) y)
      Θ.inv_hom_id
  have h2 : φb.val.app (op ⊤) y = φ x :=
    congrArg (fun g : H k ⟶ (gammaF Y).obj (SheafOfModules.unit _) ↦ g.hom x)
      (((assocAdj Y).homEquiv_unit _ _ φb).symm.trans
        (((assocAdj Y).homEquiv _ _).apply_symm_apply _))
  have key : ψ.val.app (op ⊤) σ = φ x := (congrArg (φb.val.app (op ⊤)) h1).trans h2
  let m := (E.homology k).val.map (homOfLE le_top : W ⟶ ⊤).op σ
  have nat : ψ.val.app (op W) m =
      (SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf Y.sheaf)).val.map
        (homOfLE le_top : W ⟶ ⊤).op (ψ.val.app (op ⊤) σ) :=
    PresheafOfModules.naturality_apply ψ.val _ σ
  have lin : ψ.val.app (op W) (ringSec (U := op W) t • m) =
      ringSec (U := op W) t • ψ.val.app (op W) m := (ψ.val.app _).hom.map_smul _ _
  have e1 : ringSec (U := op W) t • ψ.val.app (op W) m = 0 :=
    lin.symm.trans ((congrArg (ψ.val.app (op W)).hom (ht m)).trans (map_zero _))
  have e2 : ψ.val.app (op W) m = globalRes (φ x) W := nat.trans (congrArg _ key)
  exact (congrArg (fun z ↦ ringSec (U := op W) t • z) e2).symm.trans e1

/-- If $M \otimes_R N \cong rR$ for an idempotent $r$, then an ideal which contains all values of
linear forms on $M$ contains $r$. -/
private theorem mem_ideal_of_iso_splitObj {R : Type u} [CommRing R] (I : Ideal R)
    (M N : ModuleCat.{u} R) (hM : ∀ (φ : M →ₗ[R] R) (x : M), φ x ∈ I) {r : R}
    (hr : (scalarNatTrans r).app (ModuleCat.of R R) ≫ (scalarNatTrans r).app (ModuleCat.of R R) =
      (scalarNatTrans r).app (ModuleCat.of R R))
    (π : M ⊗ N ≅ splitObj ((scalarNatTrans r).app (ModuleCat.of R R))) : r ∈ I := by
  have e : (π.hom ≫ splitι ((scalarNatTrans r).app (ModuleCat.of R R))).hom
      (π.inv.hom ((splitπ hr).hom (1 : R))) = r := by
    change (splitι ((scalarNatTrans r).app (ModuleCat.of R R))).hom
      (π.hom.hom (π.inv.hom ((splitπ hr).hom (1 : R)))) = r
    rw [Iso.inv_hom_id_apply]
    change (splitπ hr ≫ splitι _).hom (1 : R) = r
    rw [splitπ_splitι, scalarNatTrans_app_apply, smul_eq_mul, mul_one]
  exact e ▸ mem_ideal_of_tensor I M N hM _ _

/-- Multiplication by an idempotent is idempotent. -/
private theorem scalarNatTrans_app_idem {R : Type u} [CommRing R] {r : R}
    (hr : IsIdempotentElem r) (M : ModuleCat.{u} R) :
    (scalarNatTrans r).app M ≫ (scalarNatTrans r).app M = (scalarNatTrans r).app M := by
  rw [← NatTrans.comp_app, scalarNatTrans_comp, hr.eq]

/-- The global sections $r$ with $t \cdot r|_W = 0$, for a section $t$ of $\mathcal O_Y$ on $W$. -/
def annihilatorOnOpen {W : Opens Y.carrier} (t : Y.presheaf.obj (op W)) : Ideal (GlobalRing Y) where
  carrier := {r | t * globalRes r W = 0}
  add_mem' {r s} (hr : t * globalRes r W = 0) (hs : t * globalRes s W = 0) :=
    show t * globalRes (r + s) W = 0 by rw [globalRes_add, mul_add, hr, hs, add_zero]
  zero_mem' := show t * globalRes 0 W = 0 by rw [globalRes_zero, mul_zero]
  smul_mem' c r (hr : t * globalRes r W = 0) :=
    show t * globalRes (c * r) W = 0 by rw [globalRes_mul, mul_left_comm, hr, mul_zero]

variable (Y) in
/-- A section of $\mathcal O_Y$ on $W$ which annihilates every $H^k(E)(W)$ is zero. -/
private theorem eq_zero_of_forall_smul_homology_eq_zero
    (E : CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf Y.sheaf)) ℤ)
    (hE : ∀ i, IsDirectSummandOfFiniteFree (E.X i)) (H N : ℤ → ModuleCat.{u} (GlobalRing Y))
    (eZ : HomotopyEquiv (((gammaF Y).mapHomologicalComplex (ComplexShape.up ℤ)).obj E)
      (CochainComplex.zeroDifferentialComplex H))
    {S : Finset ℤ} {f : ℤ → GlobalRing Y} (fidem : ∀ n, IsIdempotentElem (f n))
    (fsum : ∑ n ∈ S, f n = 1)
    (pair : ∀ n, Nonempty (H n ⊗ N n ≅
      splitObj ((scalarNatTrans (f n)).app (ModuleCat.of (GlobalRing Y) (GlobalRing Y)))))
    {W : Opens Y.carrier} (t : Y.presheaf.obj (op W))
    (ht : ∀ k (m : (E.homology k).val.obj (op W)), ringSec (U := op W) t • m = 0) : t = 0 := by
  have h : (1 : GlobalRing Y) ∈ annihilatorOnOpen t := fsum ▸ Ideal.sum_mem _ fun n _ ↦
    mem_ideal_of_iso_splitObj _ _ _ (fun φ x ↦ mul_globalRes_eq_zero Y E hE H eZ n φ x t (ht n))
      (scalarNatTrans_app_idem (fidem n) _) (pair n).some
  have h' : t * globalRes 1 W = 0 := h
  rwa [globalRes_one, mul_one] at h'

variable (Y) in
/-- **The splitting of the cohomology sheaves.** Let $E$, $F$ be bounded complexes of direct
summands of finite free $\mathcal O_Y$-modules such that $\mathrm{Tot}(E \otimes F)$ is homotopy
equivalent to $\mathcal O_Y[0]$. There are finitely many orthogonal idempotents $f_n$ of
$\Gamma(Y, \mathcal O_Y)$ with sum $1$ such that $f_n$ is the identity on $H^n(E)$ and $H^{-n}(F)$
and zero on the cohomology in the other degrees, no nonzero local section of $\mathcal O_Y$
annihilates every $H^k(E)$, and $H^n(E) \otimes H^{-n}(F) \cong f_n \mathcal O_Y$. -/
theorem exists_sheaf_splitting
    (E F : CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf Y.sheaf)) ℤ)
    (hE : ∀ i, IsDirectSummandOfFiniteFree (E.X i)) (hF : ∀ i, IsDirectSummandOfFiniteFree (F.X i))
    (a b a' b' : ℤ) (hEz : ∀ i, (i < a ∨ b < i) → IsZero (E.X i))
    (hFz : ∀ i, (i < a' ∨ b' < i) → IsZero (F.X i))
    (h : HomotopyEquiv (HomologicalComplex.mapBifunctor E F
      (DCAG.SheafOfModules.Tensor.sheafTensor Y.sheaf) (ComplexShape.up ℤ))
      ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj (SheafOfModules.unit _))) :
    ∃ (S : Finset ℤ) (f : ℤ → GlobalRing Y), (∀ n, IsIdempotentElem (f n)) ∧
      (∀ n m, n ≠ m → f n * f m = 0) ∧ (∀ n ∉ S, f n = 0) ∧ ∑ n ∈ S, f n = 1 ∧
      (∀ n k, smulHom (f n) (E.homology k) = if k = n then 𝟙 _ else 0) ∧
      (∀ n k, smulHom (f n) (F.homology k) = if k = -n then 𝟙 _ else 0) ∧
      (∀ {W : Opens Y.carrier} (t : Y.presheaf.obj (op W)),
        (∀ k (m : (E.homology k).val.obj (op W)), ringSec (U := op W) t • m = 0) → t = 0) ∧
      ∀ n, Nonempty (((DCAG.SheafOfModules.Tensor.sheafTensor Y.sheaf).obj (E.homology n)).obj
        (F.homology (-n)) ≅
          splitObj (C := Mod Y.sheaf) (smulHom (f n) (SheafOfModules.unit _))) := by
  obtain ⟨S, f, fidem, fortho, fzero, fsum, fact, gact, ⟨eZ⟩, ⟨eZ'⟩, pair⟩ :=
    exists_ring_splitting Y E F hE hF a b a' b' hEz hFz h
  let Θ := homologyIsoOfZeroDiff Y E hE _ eZ
  let Θ' := homologyIsoOfZeroDiff Y F hF _ eZ'
  let RR := ModuleCat.of (GlobalRing Y) (GlobalRing Y)
  refine ⟨S, f, fidem, fortho, fzero, fsum, fun n k ↦ smulHom_eq_of_iso (Θ k) (fact n k),
    fun n k ↦ smulHom_eq_of_iso (Θ' k) (by simpa only [neg_neg] using gact (-n) k),
    fun t ht ↦ eq_zero_of_forall_smul_homology_eq_zero Y E hE _ _ eZ fidem fsum pair t ht,
    fun n ↦ ?_⟩
  obtain ⟨π⟩ := pair n
  let u := associatedSheafUnitIso Y (RingHom.id (GlobalRing Y))
  have hu : u.hom ≫ smulHom (f n) (SheafOfModules.unit _) =
      smulHom (f n) ((assocR Y).obj RR) ≫ u.hom := smulHom_naturality (f n) u.hom
  exact ⟨((DCAG.SheafOfModules.Tensor.sheafTensor Y.sheaf).mapIso (Θ n)).app _ ≪≫
    ((DCAG.SheafOfModules.Tensor.sheafTensor Y.sheaf).obj _).mapIso (Θ' (-n)) ≪≫
    (assocTensorSheafTensorIso Y _ _).symm ≪≫ (assocR Y).mapIso π ≪≫
    mapSplitObjIso (assocR Y) (scalarNatTrans_app_idem (fidem n) RR) ≪≫
    splitObjCongr (assocF_map_scalarNatTrans Y RR (f n)) ≪≫
    splitObjIsoOfIso u hu⟩

/-- $t|_W = t$ for a section $t$ on $W$. -/
theorem resLE_refl {W : Opens Y.carrier} (h : W ≤ W) (t : Y.presheaf.obj (op W)) :
    resLE h t = t := by
  rw [resLE, show (homOfLE h : W ⟶ W) = 𝟙 _ from rfl, op_id, Y.presheaf.map_id,
    ConcreteCategory.id_apply]

variable (Y) in
/-- Bounded complexes $E$, $F$ of direct summands of finite free $\mathcal O_Y$-modules such that
$\mathrm{Tot}(E \otimes F)$ is homotopy equivalent to $\mathcal O_Y[0]$ have a local splitting on
$Y$. -/
theorem nonempty_localSplitting_top
    (E F : CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf Y.sheaf)) ℤ)
    (hE : ∀ i, IsDirectSummandOfFiniteFree (E.X i)) (hF : ∀ i, IsDirectSummandOfFiniteFree (F.X i))
    (a b a' b' : ℤ) (hEz : ∀ i, (i < a ∨ b < i) → IsZero (E.X i))
    (hFz : ∀ i, (i < a' ∨ b' < i) → IsZero (F.X i))
    (h : HomotopyEquiv (HomologicalComplex.mapBifunctor E F
      (DCAG.SheafOfModules.Tensor.sheafTensor Y.sheaf) (ComplexShape.up ℤ))
      ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj (SheafOfModules.unit _))) :
    Nonempty (LocalSplitting E F (⊤ : Opens Y.carrier)) := by
  obtain ⟨S, f, fidem, fortho, fzero, fsum, hsE, hsF, faith, pair⟩ :=
    exists_sheaf_splitting Y E F hE hF a b a' b' hEz hFz h
  refine ⟨⟨S, f, fidem, fortho, fzero, fsum, fun n k W hW m ↦ smul_of_smulHom_eq (hsE n k) hW m,
    fun n k W hW m ↦ smul_of_smulHom_eq (hsF n k) hW m, fun {W} _ t ht ↦ faith t fun k m ↦ by
      simpa only [resLE_refl] using ht k le_rfl m, fun n e _ he ↦ ?_⟩⟩
  obtain rfl : e = f n :=
    (globalRes_top e).symm.trans ((he le_rfl).trans (resLE_refl le_rfl (f n)))
  obtain ⟨π⟩ := pair n
  exact ⟨(Y.restrictModules ⊤).mapIso π⟩

end DCAG.Cohomology.InvertibleDerived

end
