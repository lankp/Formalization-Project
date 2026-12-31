/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/InvertibleDerivedLocalStalk.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOfSheaves.InvertibleDerived.TensorRestrictScalars
public import Preliminaries.MoreOnAlgebra.DerivedCategory.ZeroDifferentialCoproduct
import Preliminaries.CommutativeAlgebra.LocalRing.IdempotentElem
import Preliminaries.ModulesOnSites.Sheaf.TrivialRingSheafModules

/-!
# Product decompositions of the structure sheaf near a point with local stalk

Let $\mathcal O_X = \prod_n \mathcal O_n$ be a locally finite product decomposition of the structure
sheaf of a ringed space.  A point whose stalk is a local ring has a neighbourhood on which exactly
one factor is not zero.

## Main definitions

* `DCAG.Cohomology.InvertibleDerived.ProductDecomposition.compHom`: the component of a section of
  $\mathcal O_X$ in $\mathcal O_n$.
* `DCAG.Cohomology.InvertibleDerived.ProductDecomposition.idemSection`: the idempotent section $e_n$
  of $\mathcal O_X$ that cuts out $\mathcal O_n$.

## Main results

* `DCAG.Cohomology.InvertibleDerived.ProductDecomposition.exists_nhd_unique_factor`: near a point
  with local stalk all factors but one are zero.
* `DCAG.Cohomology.InvertibleDerived.ProductDecomposition.bijective_compHom_of_subsingleton`: where
  only $\mathcal O_{n_0}$ is not zero, $\mathcal O_X \to \mathcal O_{n_0}$ is bijective.
* `DCAG.Cohomology.InvertibleDerived.nonempty_iso_single_restrict_of_subsingleton`: there the
  complex $\bigoplus_n H^n[-n]$ is $H^{n_0}[-n_0]$.

## References

* [Stacks Project, Tag 0FPG](https://stacks.math.columbia.edu/tag/0FPG)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
open DCAG.SheafOfModules.RingSheafProductFactor StrictlyPerfect

universe u

namespace DCAG.Cohomology.InvertibleDerived

namespace ProductDecomposition

variable {X : RingedSpace.{u, u}}

/-- The component in $\mathcal O_n(U)$ of a section of $\mathcal O_X$ over $U$. -/
def compHom (D : ProductDecomposition X) (n : ℤ) (U : (Opens X.carrier)ᵒᵖ) :
    X.presheaf.obj U ⟶ (D.factor n).obj.obj U :=
  (D.productPresentation.π n).hom.app U

/-- A section of $\mathcal O_X$ is determined by its components. -/
theorem comp_injective (D : ProductDecomposition X) {U : (Opens X.carrier)ᵒᵖ}
    {s s' : X.presheaf.obj U} (h : ∀ n : ℤ, D.compHom n U s = D.compHom n U s') : s = s' :=
  D.productPresentation.injective h

/-- If $\mathcal O_n(U) = 0$ and $V \subseteq U$, then $\mathcal O_n(V) = 0$. -/
private theorem subsingleton_factor_of_le (D : ProductDecomposition X) (n : ℤ)
    {U V : Opens X.carrier} (hVU : V ≤ U)
    (h : Subsingleton ((D.factor n).obj.obj (op U))) :
    Subsingleton ((D.factor n).obj.obj (op V)) := by
  have h1 : Subsingleton
      ((DCAG.SheafOfModules.Tensor.ringSheaf (D.factor n)).obj.obj (op U)) := h
  exact DCAG.SheafOfModules.subsingleton_of_subsingleton_of_le (homOfLE hVU) h1

/-- The section $e_n$ of $\mathcal O_X$ over $U$ with component $1$ in $\mathcal O_n$ and $0$ in the
other factors. -/
def idemSection (D : ProductDecomposition X) (n : ℤ) (U : (Opens X.carrier)ᵒᵖ) :
    X.presheaf.obj U :=
  D.productPresentation.inclSection n U 1

/-- The component of $e_n$ in $\mathcal O_n$ is $1$. -/
theorem comp_idemSection_self (D : ProductDecomposition X) (n : ℤ)
    (U : (Opens X.carrier)ᵒᵖ) :
    D.compHom n U (D.idemSection n U) = 1 :=
  D.productPresentation.app_inclSection_self n U 1

/-- The component of $e_n$ in $\mathcal O_m$ is $0$ for $m \neq n$. -/
theorem comp_idemSection_of_ne (D : ProductDecomposition X) {n m : ℤ} (hmn : m ≠ n)
    (U : (Opens X.carrier)ᵒᵖ) :
    D.compHom m U (D.idemSection n U) = 0 :=
  D.productPresentation.app_inclSection_of_ne hmn U 1

/-- The section $e_n$ is idempotent. -/
theorem isIdempotentElem_idemSection (D : ProductDecomposition X) (n : ℤ)
    (U : (Opens X.carrier)ᵒᵖ) : IsIdempotentElem (D.idemSection n U) := by
  refine D.comp_injective fun m ↦ ?_
  rw [map_mul]
  by_cases h : m = n
  · subst h
    rw [D.comp_idemSection_self, one_mul]
  · rw [D.comp_idemSection_of_ne h, mul_zero]

/-- $e_n e_m = 0$ for $n \neq m$. -/
theorem idemSection_mul_of_ne (D : ProductDecomposition X) {n m : ℤ} (hnm : n ≠ m)
    (U : (Opens X.carrier)ᵒᵖ) :
    D.idemSection n U * D.idemSection m U = 0 := by
  refine D.comp_injective fun k ↦ ?_
  rw [map_mul, map_zero]
  by_cases h : k = n
  · subst h
    rw [D.comp_idemSection_of_ne hnm, mul_zero]
  · rw [D.comp_idemSection_of_ne h, zero_mul]

/-- If $\mathcal O_n(U) = 0$ for $n \notin S$, then $\sum_{n \in S} e_n = 1$ over $U$. -/
theorem sum_idemSection (D : ProductDecomposition X) (U : (Opens X.carrier)ᵒᵖ)
    (S : Finset ℤ) (hS : ∀ n ∉ S, Subsingleton ((D.factor n).obj.obj U)) :
    ∑ n ∈ S, D.idemSection n U = 1 := by
  refine D.comp_injective fun m ↦ ?_
  rw [map_sum, map_one]
  by_cases hm : m ∈ S
  · rw [Finset.sum_eq_single_of_mem m hm
      fun b _ hbm ↦ D.comp_idemSection_of_ne (Ne.symm hbm) U]
    exact D.comp_idemSection_self m U
  · exact (hS m hm).elim _ _

/-- If $e_n = 0$ over $U$, then $\mathcal O_n(U) = 0$. -/
theorem subsingleton_factor_of_idemSection_eq_zero (D : ProductDecomposition X) (n : ℤ)
    (U : (Opens X.carrier)ᵒᵖ) (h : D.idemSection n U = 0) :
    Subsingleton ((D.factor n).obj.obj U) := by
  have h1 : (1 : (D.factor n).obj.obj U) = 0 := by
    rw [← D.comp_idemSection_self n U, h, map_zero]
  exact subsingleton_of_forall_eq 0 fun a ↦ by rw [← mul_one a, h1, mul_zero]

/-- The restriction of $e_n$ to a smaller open subset is $e_n$. -/
theorem map_idemSection (D : ProductDecomposition X) (n : ℤ)
    {U V : (Opens X.carrier)ᵒᵖ} (f : U ⟶ V) :
    X.presheaf.map f (D.idemSection n U) = D.idemSection n V := by
  have h := D.productPresentation.map_inclSection n f (1 : (D.factor n).obj.obj U)
  rwa [map_one] at h

/-- If the germ of $e_n$ at $x$ is zero, then $\mathcal O_n$ is zero on a neighbourhood of $x$. -/
private theorem exists_nhd_subsingleton_factor_of_germ_eq_zero (D : ProductDecomposition X)
    {U : Opens X.carrier} {x : X.carrier} (hxU : x ∈ U) (n : ℤ)
    (h : X.presheaf.germ U x hxU (D.idemSection n (op U)) = 0) :
    ∃ W : Opens X.carrier, x ∈ W ∧ W ≤ U ∧ Subsingleton ((D.factor n).obj.obj (op W)) := by
  obtain ⟨W, hxW, iU, _, hW⟩ := X.presheaf.germ_eq x hxU hxU (D.idemSection n (op U))
    (0 : X.presheaf.obj (op U)) (by rwa [map_zero])
  exact ⟨W, hxW, leOfHom iU, D.subsingleton_factor_of_idemSection_eq_zero n (op W)
    (by rw [← D.map_idemSection n iU.op, hW, map_zero])⟩

/-- If the stalk at $x$ is a local ring and $\sum_{n \in S} e_n = 1$ near $x$, then one $e_n$ has
germ $1$ and the others have germ $0$. -/
private theorem exists_germ_idemSection_eq_zero (D : ProductDecomposition X) {U : Opens X.carrier}
    {x : X.carrier} (hx : IsLocalRing (X.presheaf.stalk x)) (hxU : x ∈ U) (S : Finset ℤ)
    (hS : ∑ n ∈ S, D.idemSection n (op U) = 1) :
    ∃ n₀ : ℤ, ∀ n, n ≠ n₀ → X.presheaf.germ U x hxU (D.idemSection n (op U)) = 0 := by
  have hidem (n : ℤ) := (D.isIdempotentElem_idemSection n (op U)).map (X.presheaf.germ U x hxU).hom
  obtain ⟨n₀, -, hn₀⟩ : ∃ n₀ ∈ S, X.presheaf.germ U x hxU (D.idemSection n₀ (op U)) ≠ 0 := by
    refine Finset.exists_ne_zero_of_sum_ne_zero ?_
    rw [← map_sum, hS, map_one]
    exact one_ne_zero
  refine ⟨n₀, fun n hn ↦ ?_⟩
  have h₀ := (IsLocalRing.isIdempotentElem_eq_zero_or_one (hidem n₀)).resolve_left hn₀
  have h := congrArg (X.presheaf.germ U x hxU) (D.idemSection_mul_of_ne hn (op U))
  rw [map_mul, map_zero] at h
  exact (mul_one _).symm.trans ((congrArg (_ * ·) h₀.symm).trans h)

/-- If the stalk of $\mathcal O_X$ at $x$ is a local ring, then on a neighbourhood of $x$ all
factors but one are zero. -/
theorem exists_nhd_unique_factor (D : ProductDecomposition X) (x : X.carrier)
    (hx : IsLocalRing (X.presheaf.stalk x)) :
    ∃ (V : Opens X.carrier) (n₀ : ℤ), x ∈ V ∧
      ∀ n, n ≠ n₀ → Subsingleton ((D.factor n).obj.obj (op V)) := by
  classical
  obtain ⟨U, hxU, hfin⟩ := D.locallyFinite x
  set S : Finset ℤ := hfin.toFinset
  have hout : ∀ n ∉ S, Subsingleton ((D.factor n).obj.obj (op U)) := fun n hn ↦
    by_contra fun hcon ↦ hn (hfin.mem_toFinset.mpr hcon)
  obtain ⟨n₀, hn₀⟩ := D.exists_germ_idemSection_eq_zero hx hxU S (D.sum_idemSection (op U) S hout)
  choose! W hxW hWU hWsub using fun n (hn : n ≠ n₀) ↦
    D.exists_nhd_subsingleton_factor_of_germ_eq_zero hxU n (hn₀ n hn)
  have hxV : x ∈ (S.erase n₀).inf W := by
    rw [← SetLike.mem_coe, Opens.coe_finset_inf, Finset.inf_set_eq_iInter]
    exact Set.mem_iInter₂.mpr fun n hn ↦ hxW n (Finset.ne_of_mem_erase hn)
  refine ⟨(S.erase n₀).inf W ⊓ U, n₀, ⟨hxV, hxU⟩, fun n hn ↦ ?_⟩
  by_cases hnS : n ∈ S
  · exact D.subsingleton_factor_of_le n
      (le_trans inf_le_left (Finset.inf_le (Finset.mem_erase.mpr ⟨hn, hnS⟩))) (hWsub n hn)
  · exact D.subsingleton_factor_of_le n inf_le_right (hout n hnS)

/-- If all factors but $\mathcal O_{n_0}$ are zero over $V$, then
$\mathcal O_X(W) \to \mathcal O_{n_0}(W)$ is bijective for $W \subseteq V$. -/
theorem bijective_compHom_of_subsingleton (D : ProductDecomposition X) {n₀ : ℤ}
    {V : Opens X.carrier} (hsub : ∀ n, n ≠ n₀ → Subsingleton ((D.factor n).obj.obj (op V)))
    {W : Opens X.carrier} (hWV : W ≤ V) :
    Function.Bijective fun s : X.presheaf.obj (op W) ↦ D.compHom n₀ (op W) s := by
  refine ⟨fun s s' h ↦ D.comp_injective fun m ↦ ?_, fun a ↦
    ⟨D.productPresentation.inclSection n₀ (op W) a,
      D.productPresentation.app_inclSection_self n₀ (op W) a⟩⟩
  rcases eq_or_ne m n₀ with rfl | hm
  · exact h
  · exact (D.subsingleton_factor_of_le m hWV (hsub m hm)).elim _ _

end ProductDecomposition


/-- If all factors but $\mathcal O_{n_0}$ are zero over $V$, then the restriction to $V$ of the
complex with terms $H^n$ and zero differentials is $H^{n_0}|_V$ in degree $n_0$. -/
theorem nonempty_iso_single_restrict_of_subsingleton {X : RingedSpace.{u, u}}
    (D : ProductDecomposition X)
    (H : ∀ n : ℤ, SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf (D.factor n)))
    {n₀ : ℤ} {V : Opens X.carrier}
    (hsub : ∀ n, n ≠ n₀ → Subsingleton ((D.factor n).obj.obj (op V))) :
    Nonempty (((X.restrictModules V).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (CochainComplex.zeroDifferentialComplex fun m ↦ (D.toOXMod m).obj (H m)) ≅
      (CochainComplex.singleFunctor _ n₀).obj
        ((X.restrictModules V).obj ((D.toOXMod n₀).obj (H n₀)))) := by
  set K := ((X.restrictModules V).mapHomologicalComplex (ComplexShape.up ℤ)).obj
    (CochainComplex.zeroDifferentialComplex fun m ↦ (D.toOXMod m).obj (H m))
  have hzero : ∀ i : ℤ, i ≠ n₀ → IsZero (K.X i) := fun i hi ↦
    isZero_restrict_toOXMod D i (H i) (hsub i hi) (le_refl V)
  have : CochainComplex.IsStrictlyGE K n₀ :=
    (CochainComplex.isStrictlyGE_iff K n₀).mpr fun i hi ↦ hzero i (by lia)
  have : CochainComplex.IsStrictlyLE K n₀ :=
    (CochainComplex.isStrictlyLE_iff K n₀).mpr fun i hi ↦ hzero i (by lia)
  obtain ⟨L, ⟨e⟩⟩ := CochainComplex.exists_iso_single K n₀
  refine ⟨e ≪≫ (CochainComplex.singleFunctor _ n₀).mapIso ?_⟩
  exact (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) n₀ L).symm ≪≫
    (HomologicalComplex.eval _ _ n₀).mapIso e.symm

end DCAG.Cohomology.InvertibleDerived

end
