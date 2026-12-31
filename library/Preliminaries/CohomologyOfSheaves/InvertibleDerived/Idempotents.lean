/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/InvertibleDerivedIdempotents.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Preliminaries.CohomologyOfSheaves.InvertibleDerived.Objects
public import Preliminaries.CommutativeAlgebra.Ring.IdempotentCorner
public import Preliminaries.ModulesOnSites.Sheaf.RingSheafProductFactorIsLimit

/-!
# Product decompositions of the structure sheaf from global idempotents

Let $(X, \mathcal O_X)$ be a ringed space and $(e_n)_{n \in \mathbb Z}$ a family of orthogonal
idempotents of $\Gamma(X, \mathcal O_X)$ such that near every point all but finitely many $e_n$ are
zero and the others have sum $1$.  Then $\mathcal O_X = \prod_n e_n \mathcal O_X$ is a locally
finite product decomposition.

## Main definitions

* `DCAG.Cohomology.InvertibleDerived.LocallyFiniteIdempotents`: such a family.
* `DCAG.Cohomology.InvertibleDerived.LocallyFiniteIdempotents.factor`: the sheaf of rings
  $e_n \mathcal O_X$.
* `DCAG.Cohomology.InvertibleDerived.LocallyFiniteIdempotents.productDecomposition`: the
  decomposition.
* `DCAG.Cohomology.InvertibleDerived.LocallyFiniteIdempotents.factorModule`: an $\mathcal
  O_X$-module on which $e_n$ acts as the identity, as a module over $e_n \mathcal O_X$.

## References

* [Stacks Project, Tag 0FPG](https://stacks.math.columbia.edu/tag/0FPG)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace

universe u

namespace DCAG.Cohomology.InvertibleDerived

variable {X : RingedSpace.{u, u}}

/-- The restriction of a global section of $\mathcal O_X$ to $U$. -/
def globalRes (s : X.presheaf.obj (op ⊤)) (U : Opens X.carrier) : X.presheaf.obj (op U) :=
  X.presheaf.map (homOfLE le_top).op s

/-- $(s|_U)|_V = s|_V$. -/
theorem map_globalRes (s : X.presheaf.obj (op ⊤)) {U V : Opens X.carrier} (f : op U ⟶ op V) :
    X.presheaf.map f (globalRes s U) = globalRes s V := by
  exact congrArg (fun g ↦ (ConcreteCategory.hom g) s) (X.presheaf.map_comp _ f).symm

/-- The restriction of a global section to $X$ is the section. -/
theorem globalRes_top (s : X.presheaf.obj (op ⊤)) : globalRes s ⊤ = s := by
  rw [globalRes, show (homOfLE le_top : (⊤ : Opens X.carrier) ⟶ ⊤) = 𝟙 _ from rfl, op_id,
    X.presheaf.map_id, ConcreteCategory.id_apply]

/-- $(st)|_U = s|_U t|_U$. -/
theorem globalRes_mul (s t : X.presheaf.obj (op ⊤)) (U : Opens X.carrier) :
    globalRes (s * t) U = globalRes s U * globalRes t U := map_mul _ s t

/-- $(s + t)|_U = s|_U + t|_U$. -/
theorem globalRes_add (s t : X.presheaf.obj (op ⊤)) (U : Opens X.carrier) :
    globalRes (s + t) U = globalRes s U + globalRes t U := map_add _ s t

/-- $1|_U = 1$. -/
theorem globalRes_one (U : Opens X.carrier) :
    globalRes (1 : X.presheaf.obj (op ⊤)) U = 1 := map_one _

/-- $0|_U = 0$. -/
theorem globalRes_zero (U : Opens X.carrier) :
    globalRes (0 : X.presheaf.obj (op ⊤)) U = 0 := map_zero _

/-- Two sections of $\mathcal O_X$ that agree on the members of a cover are equal. -/
theorem presheaf_eq_of_locally_eq {ι : Type*} (U : ι → Opens X.carrier) (V : Opens X.carrier)
    (iUV : ∀ i, U i ⟶ V) (hcover : V ≤ iSup U) (s t : X.presheaf.obj (op V))
    (h : ∀ i, X.presheaf.map (iUV i).op s = X.presheaf.map (iUV i).op t) : s = t :=
  TopCat.Sheaf.eq_of_locally_eq' X.sheaf U V iUV hcover s t h

/-- A compatible family of sections of $\mathcal O_X$ on the members of a cover glues to a unique
section. -/
theorem presheaf_existsUnique_gluing {ι : Type*} (U : ι → Opens X.carrier)
    (V : Opens X.carrier) (iUV : ∀ i, U i ⟶ V) (hcover : V ≤ iSup U)
    (sf : ∀ i, X.presheaf.obj (op (U i))) (h : TopCat.Presheaf.IsCompatible X.presheaf U sf) :
    ∃! s : X.presheaf.obj (op V), ∀ i, X.presheaf.map (iUV i).op s = sf i :=
  TopCat.Sheaf.existsUnique_gluing' X.sheaf U V iUV hcover sf h

section Scalars

open DCAG.SheafOfModules.DerivedMonoidal

/-- A section of $\mathcal O_X$ as a scalar for $\mathcal O_X$-modules. It is reducible, being the
section itself. -/
abbrev ringSec {U : (Opens X.carrier)ᵒᵖ} (a : X.presheaf.obj U) :
    (DCAG.SheafOfModules.Tensor.ringSheaf X.sheaf).obj.obj U := a

/-- A section of the presheaf of abelian groups of an $\mathcal O_X$-module, as a section of the
module. It is reducible, being the section itself. -/
abbrev modSec {F : Mod X.sheaf} {U : (Opens X.carrier)ᵒᵖ} (m : F.val.presheaf.obj U) :
    F.val.obj U := m

end Scalars

/-- A family $(e_n)_{n \in \mathbb Z}$ of orthogonal idempotents of $\Gamma(X, \mathcal O_X)$ such
that every point has a neighbourhood on which all but finitely many $e_n$ are zero and the others
have sum $1$. -/
structure LocallyFiniteIdempotents (X : RingedSpace.{u, u}) where
  /-- The idempotents. -/
  e : ℤ → X.presheaf.obj (op ⊤)
  /-- Each $e_n$ is idempotent. -/
  idem : ∀ n, IsIdempotentElem (e n)
  /-- $e_n e_m = 0$ for $n \neq m$. -/
  ortho : ∀ n m, n ≠ m → e n * e m = 0
  /-- Near every point all but finitely many $e_n$ are zero and the others have sum $1$. -/
  locallyFinite : ∀ x : X.carrier, ∃ (V : Opens X.carrier) (S : Finset ℤ), x ∈ V ∧
    (∀ n ∉ S, globalRes (e n) V = 0) ∧ ∑ n ∈ S, globalRes (e n) V = 1



namespace LocallyFiniteIdempotents

variable (E : LocallyFiniteIdempotents X)

/-- $e_n|_U$ is idempotent. -/
theorem idem_res (n : ℤ) (U : Opens X.carrier) : IsIdempotentElem (globalRes (E.e n) U) :=
  (E.idem n).map (X.presheaf.map (homOfLE le_top).op).hom

/-- $e_n|_U e_m|_U = 0$ for $n \neq m$. -/
theorem ortho_res {n m : ℤ} (h : n ≠ m) (U : Opens X.carrier) :
    globalRes (E.e n) U * globalRes (E.e m) U = 0 := by
  rw [← globalRes_mul, E.ortho n m h, globalRes_zero]

/-- $e_n|_V = 0$ for $n \notin S$ and $\sum_{n \in S} e_n|_V = 1$. -/
def IsSplitOn (V : Opens X.carrier) (S : Finset ℤ) : Prop :=
  (∀ n ∉ S, globalRes (E.e n) V = 0) ∧ ∑ n ∈ S, globalRes (E.e n) V = 1

/-- A family that is split on $V$ is split on every open subset of $V$. -/
theorem IsSplitOn.mono {V W : Opens X.carrier} {S : Finset ℤ} (h : E.IsSplitOn V S)
    (hWV : W ≤ V) : E.IsSplitOn W S := by
  refine ⟨fun n hn ↦ ?_, ?_⟩
  · rw [← map_globalRes (E.e n) (homOfLE hWV).op, show globalRes (E.e n) V = 0 from h.1 n hn,
      map_zero]
  · have h2 := congrArg (X.presheaf.map (homOfLE hWV).op) h.2
    rw [map_sum, map_one] at h2
    simpa only [map_globalRes] using h2

/-- Every point has a neighbourhood on which the family is split. -/
theorem exists_isSplitOn (x : X.carrier) :
    ∃ (V : Opens X.carrier) (S : Finset ℤ), x ∈ V ∧ E.IsSplitOn V S :=
  E.locallyFinite x

/-- $\sum_{n \in S} e_n s = s$ over an open subset on which the family is split. -/
theorem sum_res_mul {V : Opens X.carrier} {S : Finset ℤ} (h : E.IsSplitOn V S)
    (s : X.presheaf.obj (op V)) : ∑ n ∈ S, globalRes (E.e n) V * s = s := by
  rw [← Finset.sum_mul, h.2, one_mul]

/-- A section $s$ of $\mathcal O_X$ is determined by the sections $e_n s$. -/
theorem eq_of_res_mul_eq {U : Opens X.carrier} {s t : X.presheaf.obj (op U)}
    (h : ∀ n, globalRes (E.e n) U * s = globalRes (E.e n) U * t) : s = t := by
  classical
  choose V S hxV hV using fun x : U ↦ E.exists_isSplitOn x.1
  refine presheaf_eq_of_locally_eq (fun x : U ↦ U ⊓ V x)
    U (fun x ↦ homOfLE inf_le_left) (fun x hx ↦ Opens.mem_iSup.mpr ⟨⟨x, hx⟩, hx, hxV _⟩) s t
    fun x ↦ ?_
  have hs := (hV x).mono E (inf_le_right : U ⊓ V x ≤ V x)
  rw [← E.sum_res_mul hs (X.presheaf.map _ s), ← E.sum_res_mul hs (X.presheaf.map _ t)]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have := congrArg (X.presheaf.map (homOfLE (inf_le_left : U ⊓ V x ≤ U)).op) (h n)
  rwa [map_mul, map_mul, map_globalRes] at this

/-! ### The corner rings -/

/-- The ring $e_n \mathcal O_X(U)$. It is reducible, so that it has the ring structure of
`IsIdempotentElem.Corner`. -/
abbrev Corner (n : ℤ) (U : Opens X.carrier) : Type u := (E.idem_res n U).Corner

/-- $e_n a = a$ for $a \in e_n \mathcal O_X(U)$. -/
theorem mem_corner (n : ℤ) {U : Opens X.carrier} (a : E.Corner n U) :
    globalRes (E.e n) U * a.1 = a.1 :=
  (E.idem_res n U).mem_corner_iff_mul_left.mp a.2

/-- If $e_n|_U = 0$, then $e_n \mathcal O_X(U) = 0$. -/
theorem corner_val_eq_zero {n : ℤ} {U : Opens X.carrier} (h : globalRes (E.e n) U = 0)
    (a : E.Corner n U) : a.1 = 0 :=
  (E.mem_corner n a).symm.trans (by simp only [h, zero_mul])

/-- The element $e_n s$ of $e_n \mathcal O_X(U)$, for a section $s$ over $U$. -/
def toCorner (n : ℤ) {U : Opens X.carrier} (s : X.presheaf.obj (op U)) : E.Corner n U :=
  ⟨globalRes (E.e n) U * s, (E.idem_res n U).mem_corner_iff_mul_left.mpr
    (by rw [← mul_assoc, (E.idem_res n U).eq])⟩

/-- The section of $\mathcal O_X$ given by `toCorner n s` is $e_n s$. -/
theorem toCorner_val (n : ℤ) {U : Opens X.carrier} (s : X.presheaf.obj (op U)) :
    (E.toCorner n s).1 = globalRes (E.e n) U * s := rfl

/-- Two elements of $e_n \mathcal O_X(U)$ are equal if they are equal in $\mathcal O_X(U)$. -/
theorem Corner.ext {n : ℤ} {U : Opens X.carrier} {a b : E.Corner n U} (h : a.1 = b.1) :
    a = b := Subtype.ext h

/-- The restriction $e_n \mathcal O_X(U) \to e_n \mathcal O_X(V)$. -/
def cornerMap (n : ℤ) {U V : Opens X.carrier} (f : op U ⟶ op V) :
    E.Corner n U →+* E.Corner n V where
  toFun a := ⟨X.presheaf.map f a.1, (E.idem_res n V).mem_corner_iff_mul_left.mpr (by
    rw [← map_globalRes (E.e n) f, ← map_mul, E.mem_corner n a])⟩
  map_one' := Corner.ext E (map_globalRes (E.e n) f)
  map_mul' a b := Corner.ext E (map_mul _ a.1 b.1)
  map_zero' := Corner.ext E (map_zero (X.presheaf.map f).hom)
  map_add' a b := Corner.ext E (map_add _ a.1 b.1)

/-- The restriction of $e_n \mathcal O_X$ is that of $\mathcal O_X$. -/
theorem cornerMap_val (n : ℤ) {U V : Opens X.carrier} (f : op U ⟶ op V)
    (a : E.Corner n U) : (E.cornerMap n f a).1 = X.presheaf.map f a.1 := rfl

/-- The presheaf of rings $U \mapsto e_n \mathcal O_X(U)$. -/
def factorPresheaf (n : ℤ) : (Opens X.carrier)ᵒᵖ ⥤ CommRingCat.{u} where
  obj U := CommRingCat.of (E.Corner n U.unop)
  map f := CommRingCat.ofHom (E.cornerMap n f)
  map_id U := by
    ext a
    exact Corner.ext E (ConcreteCategory.congr_hom (X.presheaf.map_id U) a.1)
  map_comp f g := by
    ext a
    exact Corner.ext E (ConcreteCategory.congr_hom (X.presheaf.map_comp f g) a.1)

/-- The presheaf $e_n \mathcal O_X$ is a sheaf. -/
theorem isSheaf_factorPresheaf (n : ℤ) :
    TopCat.Presheaf.IsSheaf (E.factorPresheaf n) := by
  refine (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing _).mpr fun ι U sf hsf ↦ ?_
  have hc : TopCat.Presheaf.IsCompatible X.presheaf U fun i ↦ (sf i).1 :=
    fun i j ↦ congrArg Subtype.val (hsf i j)
  obtain ⟨s, hs, hsu⟩ := presheaf_existsUnique_gluing U (iSup U) (fun i ↦ Opens.leSupr U i)
    le_rfl _ hc
  have hmem : globalRes (E.e n) (iSup U) * s = s := by
    refine presheaf_eq_of_locally_eq U (iSup U) (fun i ↦ Opens.leSupr U i) le_rfl _ _
      fun i ↦ ?_
    rw [map_mul, map_globalRes, hs i]
    exact E.mem_corner n (sf i)
  refine ⟨⟨s, (E.idem_res n _).mem_corner_iff_mul_left.mpr hmem⟩, fun i ↦ Corner.ext E (hs i),
    fun t ht ↦ Corner.ext E (hsu t.1 fun i ↦ congrArg Subtype.val (ht i))⟩

/-- The sheaf of rings $e_n \mathcal O_X$. -/
def factor (n : ℤ) : Sheaf (Opens.grothendieckTopology X.carrier) CommRingCat.{u} :=
  ⟨E.factorPresheaf n, E.isSheaf_factorPresheaf n⟩

/-- $(e_n s)|_V = e_n (s|_V)$. -/
theorem toCorner_naturality (n : ℤ) {U V : Opens X.carrier} (f : op U ⟶ op V)
    (s : X.presheaf.obj (op U)) :
    E.cornerMap n f (E.toCorner n s) = E.toCorner n (X.presheaf.map f s) :=
  Corner.ext E (by rw [cornerMap_val, toCorner_val, toCorner_val, map_mul, map_globalRes])

/-- The ring homomorphism $\mathcal O_X(U) \to e_n \mathcal O_X(U)$, $s \mapsto e_n s$. -/
def toCornerHom (n : ℤ) (U : Opens X.carrier) : X.presheaf.obj (op U) →+* E.Corner n U where
  toFun s := E.toCorner n s
  map_one' := Corner.ext E (mul_one _)
  map_mul' s t := Corner.ext E ((E.idem_res n U).mul_mul_eq s t)
  map_zero' := Corner.ext E (mul_zero _)
  map_add' s t := Corner.ext E (mul_add _ s t)

/-- The projection $\mathcal O_X \to e_n \mathcal O_X$, as a morphism of sheaves of rings. -/
def proj (n : ℤ) :
    (X.sheaf : Sheaf (Opens.grothendieckTopology X.carrier) CommRingCat.{u}) ⟶ E.factor n :=
  ObjectProperty.homMk
    { app := fun U ↦ CommRingCat.ofHom (E.toCornerHom n U.unop)
      naturality := fun U V f ↦ by
        ext s
        exact (E.toCorner_naturality n f s).symm }

/-- The projection maps $s$ to $e_n s$. -/
theorem proj_app_val (n : ℤ) (U : (Opens X.carrier)ᵒᵖ) (s : X.presheaf.obj U) :
    ((E.proj n).hom.app U s).1 = globalRes (E.e n) U.unop * s := rfl

section Surjective

variable {U : Opens X.carrier} (a : ∀ n, E.Corner n U) {W : Opens X.carrier} (S : Finset ℤ)
  (i : W ⟶ U)

/-- $\sum_{n \in S} a_n|_W$, for sections $a_n$ of $e_n \mathcal O_X$ over $U$. -/
private def sumRes : X.presheaf.obj (op W) :=
  ∑ n ∈ S, X.presheaf.map i.op (a n).1

/-- $e_m \sum_{n \in S} a_n|_W = a_m|_W$ if the family is split on $W$. -/
private theorem globalRes_mul_sumRes (hS : E.IsSplitOn W S) (m : ℤ) :
    globalRes (E.e m) W * E.sumRes a S i = X.presheaf.map i.op (a m).1 := by
  have hterm (n : ℤ) : globalRes (E.e m) W * X.presheaf.map i.op (a n).1 =
      if n = m then X.presheaf.map i.op (a m).1 else 0 := by
    have han := E.mem_corner n (a n)
    split_ifs with hnm
    · subst hnm
      rw [← map_globalRes (E.e n) i.op, ← map_mul, han]
    · rw [← han, map_mul, map_globalRes, ← mul_assoc, E.ortho_res (Ne.symm hnm), zero_mul]
  rw [sumRes, Finset.mul_sum]
  simp_rw [hterm]
  rw [Finset.sum_ite_eq']
  split_ifs with hm
  · rfl
  · rw [← E.mem_corner m (a m), map_mul, map_globalRes, hS.1 m hm, zero_mul]

/-- The restriction of $\sum_{n \in S} a_n|_W$ to $Y$ is $\sum_{n \in S} a_n|_Y$. -/
private theorem map_sumRes {Y : Opens X.carrier} (j : Y ⟶ W) :
    X.presheaf.map j.op (E.sumRes a S i) = E.sumRes a S (j ≫ i) := by
  rw [sumRes, sumRes, map_sum]
  simp_rw [← ConcreteCategory.comp_apply, ← X.presheaf.map_comp, ← op_comp]

include a in
/-- Every family of sections $a_n$ of $e_n \mathcal O_X$ over $U$ comes from a section of
$\mathcal O_X$. -/
private theorem exists_forall_toCorner_eq :
    ∃ s : X.presheaf.obj (op U), ∀ m, E.toCorner m s = a m := by
  choose V S hxV hV using fun x : U ↦ E.exists_isSplitOn x.1
  let W (x : U) : Opens X.carrier := U ⊓ V x
  let j (x : U) : W x ⟶ U := homOfLE inf_le_left
  have hW (x : U) : E.IsSplitOn (W x) (S x) := (hV x).mono E inf_le_right
  have hU : U ≤ iSup W := fun x hx ↦ Opens.mem_iSup.mpr ⟨⟨x, hx⟩, hx, hxV _⟩
  obtain ⟨s, hs, -⟩ := presheaf_existsUnique_gluing W U j hU (fun x ↦ E.sumRes a (S x) (j x))
    fun x y ↦ E.eq_of_res_mul_eq fun m ↦
      ((congrArg _ (E.map_sumRes a (S x) (j x) (Opens.infLELeft _ _))).trans
        (E.globalRes_mul_sumRes a (S x) _ ((hW x).mono E inf_le_left) m)).trans
      ((congrArg _ (E.map_sumRes a (S y) (j y) (Opens.infLERight _ _))).trans
        (E.globalRes_mul_sumRes a (S y) _ ((hW y).mono E inf_le_right) m)).symm
  refine ⟨s, fun m ↦ Corner.ext E (presheaf_eq_of_locally_eq W U j hU _ _ fun x ↦ ?_)⟩
  rw [toCorner_val, map_mul, map_globalRes, hs x]
  exact E.globalRes_mul_sumRes a (S x) (j x) (hW x) m

end Surjective

/-- The projections $\mathcal O_X \to e_n \mathcal O_X$ make $\mathcal O_X$ the product of the
$e_n \mathcal O_X$. -/
def productPresentation :
    DCAG.SheafOfModules.RingSheafProductFactor.ProductPresentation
      (X.sheaf : Sheaf (Opens.grothendieckTopology X.carrier) CommRingCat.{u}) E.factor where
  π := E.proj
  injective U s t h := E.eq_of_res_mul_eq fun n ↦ congrArg Subtype.val (h n)
  surjective U a := by
    exact (E.exists_forall_toCorner_eq (U := U.unop) a)

/-- The locally finite product decomposition $\mathcal O_X = \prod_n e_n \mathcal O_X$. -/
def productDecomposition : ProductDecomposition X where
  factor := E.factor
  iso := E.productPresentation.isLimit.conePointUniqueUpToIso
    (productIsProduct _)
  locallyFinite x := by
    obtain ⟨V, S, hxV, hV⟩ := E.exists_isSplitOn x
    refine ⟨V, hxV, (S : Set ℤ).toFinite.subset fun n hn ↦ ?_⟩
    by_contra hnS
    refine hn ⟨fun a b ↦ Corner.ext E ?_⟩
    exact (E.corner_val_eq_zero (hV.1 n hnS) a).trans (E.corner_val_eq_zero (hV.1 n hnS) b).symm

/-- The projections of the decomposition are $s \mapsto e_n s$. -/
theorem productDecomposition_iso_hom_π (n : ℤ) :
    E.productDecomposition.iso.hom ≫ Pi.π E.factor n = E.proj n :=
  E.productPresentation.isLimit.conePointUniqueUpToIso_hom_comp
    (productIsProduct _) ⟨n⟩

/-! ### Modules on which an idempotent acts as the identity -/

open DCAG.SheafOfModules.DerivedMonoidal

/-- $e_n$ acts as the identity on the $\mathcal O_X$-module $F$. -/
def ActsAsOne (n : ℤ) (F : Mod X.sheaf) : Prop :=
  ∀ (U : (Opens X.carrier)ᵒᵖ) (m : F.val.obj U), ringSec (U := U) (globalRes (E.e n) U.unop) • m = m

section ActsAsOne

variable {E} {n : ℤ} {F : Mod X.sheaf} (hF : E.ActsAsOne n F)

/-- The $e_n \mathcal O_X(U)$-module structure on $F(U)$, if $e_n$ acts as the identity on $F$. It
is reducible, as a module structure that is used as an instance. -/
abbrev cornerModuleStruct (U : (Opens X.carrier)ᵒᵖ) :
    Module ((DCAG.SheafOfModules.Tensor.ringSheaf (E.factor n)).obj.obj U)
      (F.val.presheaf.obj U) where
  smul c m := ringSec (U := U) c.1 • modSec m
  one_smul m := hF U m
  mul_smul a b m := mul_smul (ringSec (U := U) a.1) (ringSec (U := U) b.1) (modSec m)
  smul_zero a := smul_zero (A := F.val.obj U) (ringSec (U := U) a.1)
  smul_add a m m' := smul_add (ringSec (U := U) a.1) (modSec m) (modSec m')
  add_smul a b m := add_smul (ringSec (U := U) a.1) (ringSec (U := U) b.1) (modSec m)
  zero_smul m := zero_smul _ (modSec m)

/-- An $\mathcal O_X$-module on which $e_n$ acts as the identity, as an $e_n \mathcal
O_X$-module. -/
def factorModule :
    SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf (E.factor n)) :=
  letI := cornerModuleStruct hF
  { val := PresheafOfModules.ofPresheaf F.val.presheaf fun U _ f c m ↦
      F.val.map_smul f (ringSec (U := U) c.1) (modSec m)
    isSheaf := F.isSheaf }

end ActsAsOne

/-- The projections of the decomposition are $s \mapsto e_n s$, as morphisms of sheaves of rings. -/
theorem productDecomposition_proj (n : ℤ) :
    E.productDecomposition.proj n =
      (sheafCompose _ (forget₂ CommRingCat.{u} RingCat.{u})).map (E.proj n) := by
  rw [ProductDecomposition.proj]
  exact congrArg (sheafCompose _ (forget₂ CommRingCat.{u} RingCat.{u})).map
    (E.productDecomposition_iso_hom_π n)

section ActsAsOne

variable {E} {n : ℤ} {F : Mod X.sheaf} (hF : E.ActsAsOne n F)

include hF in
/-- $(e_n r) m = r m$ if $e_n$ acts as the identity on $F$. -/
theorem smul_eq_of_actsAsOne (U : (Opens X.carrier)ᵒᵖ)
    (r : (DCAG.SheafOfModules.Tensor.ringSheaf X.sheaf).obj.obj U) (m : F.val.obj U) :
    (ringSec (U := U) (globalRes (E.e n) U.unop) * r) • m = r • m := by
  have hc : ringSec (U := U) (globalRes (E.e n) U.unop) * r =
      r * ringSec (U := U) (globalRes (E.e n) U.unop) :=
    mul_comm (G := ↑(X.presheaf.obj U)) (globalRes (E.e n) U.unop) r
  exact (congrArg (· • m) hc).trans ((mul_smul r _ m).trans (congrArg (r • ·) (hF U m)))

/-- Restricting `factorModule` along $\mathcal O_X \to e_n \mathcal O_X$ gives back $F$. -/
def restrictScalarsProjFactorModuleIso :
    (SheafOfModules.restrictScalars
      ((sheafCompose _ (forget₂ CommRingCat.{u} RingCat.{u})).map (E.proj n))).obj
        (factorModule hF) ≅ F where
  hom := ⟨PresheafOfModules.homMk (𝟙 F.val.presheaf) fun U r m ↦
    smul_eq_of_actsAsOne hF U r m⟩
  inv := ⟨PresheafOfModules.homMk (𝟙 F.val.presheaf) fun U r m ↦
    (smul_eq_of_actsAsOne hF U r m).symm⟩
  hom_inv_id := rfl
  inv_hom_id := rfl

/-- The $\mathcal O_X$-module given by `factorModule` is $F$. -/
def toOXModFactorModuleIso :
    (E.productDecomposition.toOXMod n).obj (factorModule hF) ≅ F :=
  (eqToIso (congrArg SheafOfModules.restrictScalars (E.productDecomposition_proj n))).app _ ≪≫
    restrictScalarsProjFactorModuleIso hF

end ActsAsOne

end LocallyFiniteIdempotents

end DCAG.Cohomology.InvertibleDerived

end
