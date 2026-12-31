/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/InvertibleDerivedLocalIdempotents.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOfSheaves.InvertibleDerived.IdempotentSplitting
public import Preliminaries.CohomologyOfSheaves.InvertibleDerived.LocalGenerators
import Preliminaries.CohomologyOfSheaves.InvertibleDerived.FactorInvertible
import Preliminaries.CohomologyOfSheaves.InvertibleDerived.FactorUnit

/-!
# Glueing local splittings by idempotents

Let $K$ and $K'$ be complexes of $\mathcal O_X$-modules on a ringed space such that near every point
the cohomology of $K$ and $K'$ is split by finitely many orthogonal idempotents of $\mathcal O_X$
with sum $1$.  The idempotents glue to global ones, $\mathcal O_X = \prod_n \mathcal O_n$ is a
locally finite product, and $K$ is a direct sum of invertible $\mathcal O_n$-modules $H^n[-n]$ in
the derived category (`DCAG.Cohomology.InvertibleDerived.HasInvertibleModuleDecomposition`).

## Main definitions

* `DCAG.Cohomology.InvertibleDerived.LocalSplitting`: a splitting over an open subset.
* `DCAG.Cohomology.InvertibleDerived.glueIdempotents`: the global idempotents.

## Main results

* `DCAG.Cohomology.InvertibleDerived.hasInvertibleModuleDecomposition_of_localSplitting`: $K$
  has this decomposition.

## References

* [Stacks Project, Tag 0FPG](https://stacks.math.columbia.edu/tag/0FPG)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
open StrictlyPerfect DCAG.SheafOfModules.DerivedMonoidal

universe u d

namespace DCAG.Cohomology.InvertibleDerived

variable {X : RingedSpace.{u, u}}

/-- The restriction to $W$ of a section of $\mathcal O_X$ over $V \supseteq W$. It is reducible,
being a value of the restriction map. -/
abbrev resLE {V W : Opens X.carrier} (h : W ≤ V) (s : X.presheaf.obj (op V)) :
    X.presheaf.obj (op W) :=
  X.presheaf.map (homOfLE h).op s

/-- Finitely many orthogonal idempotents $f_n$ of $\mathcal O_X(V)$ with sum $1$ such that $f_n$
acts on $H^k(K)|_V$ as $1$ for $k = n$ and as $0$ otherwise, and on $H^k(K')|_V$ as $1$ for $k = -n$
and as $0$ otherwise; no section of $\mathcal O_V$ except $0$ acts as $0$ on all $H^k(K)$; and
$H^n(K) \otimes H^{-n}(K')$ is isomorphic to $f_n \mathcal O_V$. -/
structure LocalSplitting (K K' : CochainComplex (Mod X.sheaf) ℤ) (V : Opens X.carrier) where
  /-- The degrees that occur over $V$. -/
  S : Finset ℤ
  /-- The idempotents $f_n$. -/
  f : ℤ → X.presheaf.obj (op V)
  /-- Each $f_n$ is idempotent. -/
  idem : ∀ n, IsIdempotentElem (f n)
  /-- $f_n f_m = 0$ for $n \neq m$. -/
  ortho : ∀ n m, n ≠ m → f n * f m = 0
  /-- $f_n = 0$ for $n \notin S$. -/
  eq_zero : ∀ n ∉ S, f n = 0
  /-- $\sum_{n \in S} f_n = 1$. -/
  sum_eq_one : ∑ n ∈ S, f n = 1
  /-- $f_n$ acts on $H^k(K)|_V$ as $1$ for $k = n$ and as $0$ otherwise. -/
  smul : ∀ (n k : ℤ) {W : Opens X.carrier} (hW : W ≤ V) (m : (K.homology k).val.obj (op W)),
    ringSec (U := op W) (resLE hW (f n)) • m = if k = n then m else 0
  /-- $f_n$ acts on $H^k(K')|_V$ as $1$ for $k = -n$ and as $0$ otherwise. -/
  smul' : ∀ (n k : ℤ) {W : Opens X.carrier} (hW : W ≤ V) (m : (K'.homology k).val.obj (op W)),
    ringSec (U := op W) (resLE hW (f n)) • m = if k = -n then m else 0
  /-- A section over an open subset of $V$ that acts as $0$ on all $H^k(K)$ is $0$. -/
  faithful : ∀ {W : Opens X.carrier} (_ : W ≤ V) (t : X.presheaf.obj (op W)),
    (∀ (k : ℤ) {W' : Opens X.carrier} (hW' : W' ≤ W) (m : (K.homology k).val.obj (op W')),
      ringSec (U := op W') (resLE hW' t) • m = 0) → t = 0
  /-- $(H^n(K) \otimes H^{-n}(K'))|_V$ is the restriction of $e \mathcal O_X$ for every global
idempotent $e$ with $e|_V = f_n$. -/
  pairing : ∀ (n : ℤ) (e : X.presheaf.obj (op ⊤)), IsIdempotentElem e →
    (∀ {W : Opens X.carrier} (hW : W ≤ V), globalRes e W = resLE hW (f n)) →
      letI := SheafOfModules.monoidalCategorySheafTensor X.sheaf
      Nonempty ((X.restrictModules V).obj
          (MonoidalCategory.tensorObj (K.homology n) (K'.homology (-n)) : Mod X.sheaf) ≅
        (X.restrictModules V).obj (splitObj (C := Mod X.sheaf)
          (smulHom e (SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf X.sheaf)))))

namespace LocalSplitting

variable {K K' : CochainComplex (Mod X.sheaf) ℤ}

/-- $(s|_W)|_{W'} = s|_{W'}$. -/
theorem resLE_resLE {V W W' : Opens X.carrier} (h : W ≤ V) (h' : W' ≤ W)
    (s : X.presheaf.obj (op V)) : resLE h' (resLE h s) = resLE (h'.trans h) s := by
  exact congrArg (fun g ↦ (ConcreteCategory.hom g) s)
    (X.presheaf.map_comp (homOfLE h).op (homOfLE h').op).symm

/-- The idempotents of two local splittings agree on the intersection of their open subsets. -/
theorem resLE_f_eq {V V' : Opens X.carrier} (A : LocalSplitting K K' V)
    (B : LocalSplitting K K' V') (n : ℤ) :
    resLE (inf_le_left : V ⊓ V' ≤ V) (A.f n) = resLE (inf_le_right : V ⊓ V' ≤ V') (B.f n) := by
  refine sub_eq_zero.mp (A.faithful inf_le_left _ fun k W' hW' m ↦ ?_)
  have hsub : resLE hW' (resLE (inf_le_left : V ⊓ V' ≤ V) (A.f n) -
      resLE (inf_le_right : V ⊓ V' ≤ V') (B.f n)) =
      resLE (hW'.trans inf_le_left) (A.f n) - resLE (hW'.trans inf_le_right) (B.f n) :=
    (map_sub _ _ _).trans (congrArg₂ (· - ·) (resLE_resLE _ _ _) (resLE_resLE _ _ _))
  exact (congrArg (fun a ↦ ringSec (U := op W') a • m) hsub).trans
    ((sub_smul (ringSec (U := op W') (resLE _ (A.f n)))
      (ringSec (U := op W') (resLE _ (B.f n))) m).trans
      (sub_eq_zero.mpr ((A.smul n k _ m).trans (B.smul n k _ m).symm)))

end LocalSplitting

section Glue

variable {K K' : CochainComplex (Mod X.sheaf) ℤ} (V : X.carrier → Opens X.carrier)
  (hxV : ∀ x, x ∈ V x) (A : ∀ x, LocalSplitting K K' (V x))

include hxV in
/-- Open neighbourhoods $V_x$ of all points $x$ cover $X$. -/
theorem iSup_eq_top_of_mem : iSup V = ⊤ :=
  top_le_iff.mp fun x _ ↦ Opens.mem_iSup.mpr ⟨x, hxV x⟩

/-- The idempotents of degree $n$ of local splittings are compatible. -/
theorem isCompatible_localSplitting (n : ℤ) :
    TopCat.Presheaf.IsCompatible X.presheaf V fun x ↦ (A x).f n :=
  fun x y ↦ (A x).resLE_f_eq (A y) n

/-- The global section of $\mathcal O_X$ that restricts to the idempotents of degree $n$. -/
def glueSplitting (n : ℤ) : X.presheaf.obj (op ⊤) :=
  (presheaf_existsUnique_gluing V ⊤ (fun _ ↦ homOfLE le_top)
    (iSup_eq_top_of_mem V hxV ▸ le_rfl) _ (isCompatible_localSplitting V A n)).exists.choose

/-- The restriction of `glueSplitting` to $V_x$ is the idempotent of degree $n$ of the splitting at
$x$. -/
theorem globalRes_glueSplitting (n : ℤ) (x : X.carrier) :
    globalRes (glueSplitting V hxV A n) (V x) = (A x).f n :=
  (presheaf_existsUnique_gluing V ⊤ (fun _ ↦ homOfLE le_top)
    (iSup_eq_top_of_mem V hxV ▸ le_rfl) _ (isCompatible_localSplitting V A n)).exists.choose_spec x

/-- The restriction of `glueSplitting` to $W \subseteq V_x$ is that of the idempotent of degree $n$
of the splitting at $x$. -/
theorem globalRes_glueSplitting_of_le (n : ℤ) (x : X.carrier) {W : Opens X.carrier}
    (h : W ≤ V x) : globalRes (glueSplitting V hxV A n) W = resLE h ((A x).f n) := by
  rw [← globalRes_glueSplitting V hxV A n x, ← map_globalRes _ (homOfLE h).op]

/-- The locally finite family of orthogonal idempotents of $\Gamma(X, \mathcal O_X)$ given by local
splittings. -/
def glueIdempotents : LocallyFiniteIdempotents X where
  e := glueSplitting V hxV A
  idem n := global_eq_of_res_eq V (iSup_eq_top_of_mem V hxV) fun x ↦ by
    rw [globalRes_mul, globalRes_glueSplitting]
    exact (A x).idem n
  ortho n m hnm := global_eq_of_res_eq V (iSup_eq_top_of_mem V hxV) fun x ↦ by
    rw [globalRes_mul, globalRes_glueSplitting, globalRes_glueSplitting, globalRes_zero]
    exact (A x).ortho n m hnm
  locallyFinite x := ⟨V x, (A x).S, hxV x, fun n hn ↦ by
      rw [globalRes_glueSplitting]
      exact (A x).eq_zero n hn, by
    simp only [globalRes_glueSplitting]
    exact (A x).sum_eq_one⟩

/-- If $f_n m = m'$ on each $W \cap V_x$, then $e_n m = m'$ over $W$. -/
private theorem globalRes_glueSplitting_smul_eq (n : ℤ) (M : Mod X.sheaf) (W : Opens X.carrier)
    (m m' : M.val.obj (op W))
    (h : ∀ x, ringSec (U := op (W ⊓ V x)) (resLE (inf_le_right : W ⊓ V x ≤ V x) ((A x).f n)) •
      M.val.map (homOfLE (inf_le_left : W ⊓ V x ≤ W)).op m =
      M.val.map (homOfLE (inf_le_left : W ⊓ V x ≤ W)).op m') :
    ringSec (U := op W) (globalRes (glueSplitting V hxV A n) W) • m = m' :=
  mod_eq_of_locally_eq _ (fun x ↦ W ⊓ V x) W (fun _ ↦ homOfLE inf_le_left)
    (fun y hy ↦ Opens.mem_iSup.mpr ⟨y, Opens.mem_inf.mpr ⟨hy, hxV y⟩⟩) _ _ fun x ↦
    (res_smulHom (glueSplitting V hxV A n) M inf_le_left m).trans
      ((congrArg (fun a ↦ ringSec (U := op (W ⊓ V x)) a • M.val.map (homOfLE inf_le_left).op m)
        (globalRes_glueSplitting_of_le V hxV A n x inf_le_right)).trans (h x))

/-- $e_n$ acts on $H^k(K)$ as $1$ for $k = n$ and as $0$ otherwise. -/
theorem actsOnHomology_glueIdempotents :
    ActsOnHomology (fun n ↦ smulNatTrans ((glueIdempotents V hxV A).e n)) K := by
  intro n k
  rw [smulNatTrans_app]
  split_ifs with hkn
  · ext W m
    exact globalRes_glueSplitting_smul_eq V hxV A n _ W.unop m m fun x ↦
      (A x).smul n k inf_le_right _ |>.trans (ite_eq_left hkn)
  · ext W m
    exact globalRes_glueSplitting_smul_eq V hxV A n _ W.unop m 0 fun x ↦
      (A x).smul n k inf_le_right _ |>.trans ((ite_eq_right hkn).trans (map_zero _).symm)

/-- $e_n$ acts as the identity on $H^{-n}(K')$. -/
theorem actsAsOne_glueIdempotents_neg (n : ℤ) :
    (glueIdempotents V hxV A).ActsAsOne n (K'.homology (-n)) := fun W m ↦
  globalRes_glueSplitting_smul_eq V hxV A n _ W.unop m m fun x ↦
    (A x).smul' n (-n) inf_le_right _ |>.trans (ite_eq_left rfl)

include hxV A in
/-- If $K$ and $K'$ have a local splitting near every point, then $K$ is a direct sum of shifted
invertible modules over the factors of a locally finite decomposition of $\mathcal O_X$
([Stacks, Tag 0FPG], condition (2)). -/
theorem hasInvertibleModuleDecomposition_of_localSplitting
    [HasDerivedCategory.{d} (Mod X.sheaf)] :
    HasInvertibleModuleDecomposition X (DerivedCategory.Q.obj K) := by
  let := SheafOfModules.monoidalCategorySheafTensor X.sheaf
  refine hasInvertibleModuleDecomposition_of_idempotents
    (actsOnHomology_glueIdempotents V hxV A) fun n ↦ ?_
  have hF' := actsAsOne_glueIdempotents_neg V hxV A n
  refine isInvertibleModule_of_restrict_tensorObj_iso (glueIdempotents V hxV A).productDecomposition
    n _ (LocallyFiniteIdempotents.factorModule hF') V hxV fun x ↦ ?_
  obtain ⟨e⟩ := (A x).pairing n ((glueIdempotents V hxV A).e n) ((glueIdempotents V hxV A).idem n)
    (fun hW ↦ globalRes_glueSplitting_of_le V hxV A n x hW)
  let t : (MonoidalCategory.tensorObj
      (((glueIdempotents V hxV A).productDecomposition.toOXMod n).obj
        (LocallyFiniteIdempotents.factorModule (actsOnHomology_glueIdempotents V hxV A |>
          actsAsOne_homology <| n)))
      (((glueIdempotents V hxV A).productDecomposition.toOXMod n).obj
        (LocallyFiniteIdempotents.factorModule hF')) : Mod X.sheaf) ≅
      MonoidalCategory.tensorObj (K.homology n) (K'.homology (-n)) :=
    MonoidalCategory.tensorIso (LocallyFiniteIdempotents.toOXModFactorModuleIso _)
      (LocallyFiniteIdempotents.toOXModFactorModuleIso hF')
  exact ⟨(X.restrictModules (V x)).mapIso t ≪≫ e ≪≫
    (X.restrictModules (V x)).mapIso ((glueIdempotents V hxV A).toOXModUnitIso n).symm⟩

end Glue

end DCAG.Cohomology.InvertibleDerived

end
