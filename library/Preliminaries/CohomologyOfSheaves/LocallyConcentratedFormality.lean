/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/LocallyConcentratedFormality.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Mathlib.Order.CompletePartialOrder
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Preliminaries.CohomologyOnSites.Slice.QuasiIsomorphismLocality
public import Preliminaries.ModulesOnSites.Sheaf.CokernelFinitePresentation
public import Preliminaries.MoreOnAlgebra.DerivedCategory.ZeroDifferentialCoproduct
public import Preliminaries.SheavesOnSpaces.Glueing.OModuleMapGluing
import Preliminaries.HomologicalAlgebra.Homology.ZeroDifferentialQuasiIso
import Preliminaries.ModulesOnSites.Sheaf.OverFiniteFree

/-!
# Complexes whose cohomology is locally in one degree

Let $X = \bigcup_i V_i$ be an open covering, $\ell_i$ integers, $R$ a sheaf of rings on $X$ and $K$
a complex of sheaves of $R$-modules.  Suppose that $H^k(K)|_{V_i} = 0$ for $k \neq \ell_i$, and that
the terms of $K$ vanish on $V_i \cap V_j$ when $\ell_i \neq \ell_j$.  Then $K \cong \bigoplus_k
H^k(K)[-k]$ in the derived category.

For a set $P$ of degrees, each term $K^k$ has an idempotent endomorphism which is the identity on
$V_i$ if $\ell_i \in P$ and zero if not.  With these, the truncations $\tau^{\leq \ell_i}
(K|_{V_i})$ glue to a subcomplex $L \subseteq K$, and there are quasi-isomorphisms $K \leftarrow L
\to \bigoplus_k H^k(K)[-k]$.

## Main definitions

* `DCAG.SheafOfModules.degreeProj`: the idempotent endomorphism for a set of degrees.
* `DCAG.SheafOfModules.LocallyConcentrated.trunc`: the complex $L$.

## Main results

* `DCAG.SheafOfModules.LocallyConcentrated.quasiIso_truncInclusion`,
  `DCAG.SheafOfModules.LocallyConcentrated.quasiIso_truncProj`: the two quasi-isomorphisms.
* `DCAG.SheafOfModules.nonempty_iso_zeroDifferentialComplex_homology_of_cover`: the isomorphism in
  the derived category.

## References

* [Stacks Project, Tag 0BQZ](https://stacks.math.columbia.edu/tag/0BQZ)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe w u

namespace DCAG.SheafOfModules

section Site

variable {C : Type*} [Category* C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}

/-- A morphism of sheaves of modules which is zero on each member of a covering is zero. -/
theorem eq_zero_of_coversTop {ι : Type*} {V : ι → C} (hV : J.CoversTop V)
    {M N : SheafOfModules.{u} R} (h : M ⟶ N)
    (hh : ∀ i, (SheafOfModules.overFunctor R (V i)).map h = 0) : h = 0 := by
  have hι : ∀ i, IsIso ((SheafOfModules.overFunctor R (V i)).map (kernel.ι h)) := by
    intro i
    let := LocalCokernel.overFunctor_preservesFiniteLimits.{_, _, u} (R := R) (V i)
    exact KernelFork.IsLimit.isIso_ι _ (KernelFork.mapIsLimit _ (kernelIsKernel h) _) (hh i)
  have := DCAG.AlgebraicGeometry.QcohRestrictEquiv.isIso_of_isIso_over hV _ hι
  exact zero_of_epi_comp (kernel.ι h) (kernel.condition h)

/-- Two morphisms of sheaves of modules which agree on each member of a covering are equal. -/
theorem hom_ext_of_coversTop {ι : Type*} {V : ι → C} (hV : J.CoversTop V)
    {M N : SheafOfModules.{u} R} {f g : M ⟶ N}
    (h : ∀ i, (SheafOfModules.overFunctor R (V i)).map f =
      (SheafOfModules.overFunctor R (V i)).map g) : f = g :=
  sub_eq_zero.1 (eq_zero_of_coversTop hV (f - g) fun i ↦ by rw [Functor.map_sub, h i, sub_self])

end Site

section Space

variable {X : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}

/-- If $\mathcal M|_U = 0$, then every section of $\mathcal M$ over an open subset of $U$ is zero.
-/
theorem eq_zero_of_isZero_overFunctor_obj {M : SheafOfModules.{u} R} {U : Opens X}
    (h : IsZero ((SheafOfModules.overFunctor R U).obj M)) {W : Opens X} (hW : W ≤ U)
    (s : M.val.obj (op W)) : s = 0 :=
  congrArg (fun f ↦ (SheafOfModules.Hom.val f).app (op (Over.mk (homOfLE hW))) s)
    (h.eq_of_src (𝟙 _) 0)

variable {ι : Type*} (V : ι → Opens X) (ℓ : ι → ℤ)

/-- The set of the pairs $(V_i, \ell_i)$.  It is an index set in the universe of $X$, as the glueing
of morphisms requires.  It is an abbreviation, so that the components of a pair are found. -/
abbrev DegreeCoverIndex : Type u := {p : Opens X × ℤ // ∃ i, V i = p.1 ∧ ℓ i = p.2}

/-- If the $V_i$ cover $X$, then so do the open sets of the pairs $(V_i, \ell_i)$. -/
theorem iSup_degreeCoverIndex (hV : ⨆ i, V i = ⊤) :
    ⨆ p : DegreeCoverIndex V ℓ, p.1.1 = ⊤ := by
  rw [eq_top_iff, ← hV]
  exact iSup_le fun i ↦ le_iSup_of_le (⟨(V i, ℓ i), i, rfl, rfl⟩ : DegreeCoverIndex V ℓ) le_rfl

/-- The endomorphism of $\mathcal M|_{V_i}$ which is the identity if $\ell_i \in P$, and zero if
not. -/
def degreeProjLocal (M : SheafOfModules.{u} R) (P : ℤ → Prop) [DecidablePred P]
    (p : DegreeCoverIndex V ℓ) : TopCat.Sheaf.LocalModuleHom M.val M.val p.1.1 where
  app W _ := if P p.1.2 then 𝟙 _ else 0
  naturality := by
    intro W W' hW hW' s
    split_ifs
    · rfl
    · simp only [ModuleCat.hom_zero, LinearMap.zero_apply, map_zero]

variable {V ℓ} in
/-- If $\mathcal M$ vanishes on $V_i \cap V_j$ whenever $\ell_i \neq \ell_j$, then the local
endomorphisms agree on the intersections. -/
theorem degreeProjLocal_app_eq {M : SheafOfModules.{u} R}
    (hM : ∀ i j, ℓ i ≠ ℓ j → IsZero ((SheafOfModules.overFunctor R (V i ⊓ V j)).obj M))
    (P : ℤ → Prop) [DecidablePred P] (p q : DegreeCoverIndex V ℓ) (W : Opens X)
    (hp : W ≤ p.1.1) (hq : W ≤ q.1.1) :
    (degreeProjLocal V ℓ M P p).app W hp = (degreeProjLocal V ℓ M P q).app W hq := by
  obtain ⟨⟨U, a⟩, i, hi, ha⟩ := p
  obtain ⟨⟨U', b⟩, j, hj, hb⟩ := q
  simp only at hi ha hj hb hp hq
  subst hi ha hj hb
  by_cases hab : P (ℓ i) ↔ P (ℓ j)
  · simp only [degreeProjLocal, hab]
  · have hne : ℓ i ≠ ℓ j := fun h ↦ hab (by rw [h])
    ext s
    rw [eq_zero_of_isZero_overFunctor_obj (hM i j hne) (le_inf hp hq) s]
    simp

/-- Let $\mathcal M$ vanish on $V_i \cap V_j$ whenever $\ell_i \neq \ell_j$, and let $P$ be a set of
degrees.  This is the endomorphism of $\mathcal M$ which is the identity on $V_i$ if $\ell_i \in P$,
and zero if not. -/
def degreeProj (hV : ⨆ i, V i = ⊤) (M : SheafOfModules.{u} R)
    (hM : ∀ i j, ℓ i ≠ ℓ j → IsZero ((SheafOfModules.overFunctor R (V i ⊓ V j)).obj M))
    (P : ℤ → Prop) [DecidablePred P] : M ⟶ M :=
  ⟨TopCat.Sheaf.LocalModuleHom.gluedHom (iSup_degreeCoverIndex V ℓ hV) M.isSheaf
    (degreeProjLocal V ℓ M P) (fun p q W hp hq ↦ degreeProjLocal_app_eq hM P p q W hp hq)⟩

variable {V ℓ}

/-- The endomorphism `degreeProj` is the identity on $V_i$ if $\ell_i \in P$, and zero if not. -/
theorem overFunctor_map_degreeProj (hV : ⨆ i, V i = ⊤) (M : SheafOfModules.{u} R)
    (hM : ∀ i j, ℓ i ≠ ℓ j → IsZero ((SheafOfModules.overFunctor R (V i ⊓ V j)).obj M))
    (P : ℤ → Prop) [DecidablePred P] (i : ι) :
    (SheafOfModules.overFunctor R (V i)).map (degreeProj V ℓ hV M hM P) =
      if P (ℓ i) then 𝟙 _ else 0 := by
  have key : ∀ T : Over (V i), (degreeProj V ℓ hV M hM P).val.app (op T.left) =
      if P (ℓ i) then 𝟙 _ else 0 := fun T ↦
    TopCat.Sheaf.LocalModuleHom.gluedHom_app (iSup_degreeCoverIndex V ℓ hV) M.isSheaf
      (degreeProjLocal V ℓ M P) (fun p q W hp hq ↦ degreeProjLocal_app_eq hM P p q W hp hq)
      (⟨(V i, ℓ i), i, rfl, rfl⟩ : DegreeCoverIndex V ℓ) T.left T.hom.le
  split_ifs with hP <;>
    refine SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun T ↦ (key T.unop).trans ?_)
  · exact ite_eq_left hP
  · exact ite_eq_right hP

namespace LocallyConcentrated

section Truncation

variable (K : CochainComplex (SheafOfModules.{u} R) ℤ) (hV : ⨆ i, V i = ⊤)
  (hX : ∀ i j k, ℓ i ≠ ℓ j → IsZero ((SheafOfModules.overFunctor R (V i ⊓ V j)).obj (K.X k)))

/-- The endomorphism `degreeProj` of $K^k$.  It is an abbreviation, so that the lemmas on
`degreeProj` apply. -/
abbrev proj (k : ℤ) (P : ℤ → Prop) [DecidablePred P] : K.X k ⟶ K.X k :=
  degreeProj V ℓ hV (K.X k) (fun i j h ↦ hX i j k h) P

/-- The endomorphism `proj` is the identity on $V_i$ if $\ell_i \in P$, and zero if not. -/
theorem overFunctor_map_proj (k : ℤ) (P : ℤ → Prop) [DecidablePred P] (i : ι) :
    (SheafOfModules.overFunctor R (V i)).map (proj K hV hX k P) =
      if P (ℓ i) then 𝟙 _ else 0 :=
  overFunctor_map_degreeProj hV _ _ P i

/-- The endomorphisms `proj` commute with the differentials. -/
@[reassoc]
theorem d_comp_proj (a b : ℤ) (P : ℤ → Prop) [DecidablePred P] :
    K.d a b ≫ proj K hV hX b P = proj K hV hX a P ≫ K.d a b := by
  refine hom_ext_of_coversTop ((Opens.coversTop_iff _ V).2 hV) fun i ↦ ?_
  simp only [Functor.map_comp, overFunctor_map_proj]
  split_ifs <;> simp

/-- If $P$ is the disjoint union of $Q$ and $Q'$, then `proj` for $P$ is the sum of those for $Q$
and $Q'$. -/
theorem proj_eq_add (k : ℤ) (P Q Q' : ℤ → Prop) [DecidablePred P] [DecidablePred Q]
    [DecidablePred Q'] (h : ∀ x, P x ↔ Q x ∨ Q' x) (h' : ∀ x, ¬ (Q x ∧ Q' x)) :
    proj K hV hX k P = proj K hV hX k Q + proj K hV hX k Q' := by
  refine hom_ext_of_coversTop ((Opens.coversTop_iff _ V).2 hV) fun i ↦ ?_
  rw [Functor.map_add, overFunctor_map_proj, overFunctor_map_proj, overFunctor_map_proj]
  have h1 := h (ℓ i)
  have h2 := h' (ℓ i)
  by_cases hQ : Q (ℓ i) <;> by_cases hQ' : Q' (ℓ i) <;> by_cases hP : P (ℓ i) <;> simp_all

/-- The term $L^k$: the sections of $K^k$ which vanish on $V_i$ if $\ell_i < k$, and whose
differential vanishes on $V_i$ if $\ell_i = k$.  It is an abbreviation, so that the lemmas on
kernels apply. -/
abbrev truncX (k : ℤ) : SheafOfModules.{u} R :=
  kernel (kernel.ι (proj K hV hX k (· < k)) ≫ K.d k (k + 1) ≫ proj K hV hX (k + 1) (· = k))

/-- The inclusion $L^k \to K^k$. -/
def truncι (k : ℤ) : truncX K hV hX k ⟶ K.X k :=
  kernel.ι _ ≫ kernel.ι _

/-- The inclusion $L^k \to K^k$ is a monomorphism. -/
instance (k : ℤ) : Mono (truncι K hV hX k) :=
  mono_comp _ _

/-- The sections of $L^k$ vanish on $V_i$ if $\ell_i < k$. -/
@[reassoc]
theorem truncι_proj (k : ℤ) : truncι K hV hX k ≫ proj K hV hX k (· < k) = 0 := by
  simp [truncι]

/-- The differential of a section of $L^k$ vanishes on $V_i$ if $\ell_i = k$. -/
@[reassoc]
theorem truncι_d_proj (k : ℤ) :
    truncι K hV hX k ≫ K.d k (k + 1) ≫ proj K hV hX (k + 1) (· = k) = 0 := by
  rw [truncι, Category.assoc]
  exact kernel.condition _

/-- The differential of a section of $L^k$ vanishes on $V_i$ if $\ell_i < k + 1$. -/
theorem truncι_d_proj_lt (k : ℤ) :
    (truncι K hV hX k ≫ K.d k (k + 1)) ≫ proj K hV hX (k + 1) (· < k + 1) = 0 := by
  rw [Category.assoc, d_comp_proj,
    proj_eq_add K hV hX k (· < k + 1) (· < k) (· = k) (fun x ↦ by lia) (fun x ↦ by lia),
    Preadditive.add_comp, Preadditive.comp_add, truncι_proj_assoc, zero_comp, zero_add,
    ← d_comp_proj, truncι_d_proj]

/-- The part of a section of $L^k$ on the $V_i$ with $\ell_i \leq k$ is a cycle of $K$. -/
theorem truncι_proj_le_d (k : ℤ) :
    (truncι K hV hX k ≫ proj K hV hX k (· ≤ k)) ≫ K.d k (k + 1) = 0 := by
  rw [Category.assoc, ← d_comp_proj,
    proj_eq_add K hV hX (k + 1) (· ≤ k) (· < k) (· = k) (fun x ↦ by lia) (fun x ↦ by lia),
    Preadditive.comp_add, Preadditive.comp_add, d_comp_proj, truncι_proj_assoc, zero_comp,
    zero_add, truncι_d_proj]

/-- The differential $L^k \to L^{k+1}$. -/
def truncD (k : ℤ) : truncX K hV hX k ⟶ truncX K hV hX (k + 1) :=
  kernel.lift _ (kernel.lift _ (truncι K hV hX k ≫ K.d k (k + 1)) (truncι_d_proj_lt K hV hX k))
    (by simp)

/-- The differential of $L$ is the restriction of that of $K$. -/
@[reassoc (attr := simp)]
theorem truncD_ι (k : ℤ) :
    truncD K hV hX k ≫ truncι K hV hX (k + 1) = truncι K hV hX k ≫ K.d k (k + 1) := by
  simp [truncD, truncι]

/-- The complex $L \subseteq K$ which on $V_i$ is the truncation $\tau^{\leq \ell_i} K$. -/
def trunc : CochainComplex (SheafOfModules.{u} R) ℤ :=
  CochainComplex.of (truncX K hV hX) (truncD K hV hX) fun k ↦ by
    rw [← cancel_mono (truncι K hV hX (k + 1 + 1))]
    simp

/-- The differential of $L$ in degree $k$ is `truncD`. -/
theorem trunc_d (k : ℤ) : (trunc K hV hX).d k (k + 1) = truncD K hV hX k :=
  CochainComplex.of_d _ _ _

/-- The inclusion $L \to K$. -/
def truncInclusion : trunc K hV hX ⟶ K where
  f := truncι K hV hX
  comm' := by
    rintro i j rfl
    rw [trunc_d]
    exact (truncD_ι K hV hX i).symm

/-- On $V_m$ the differential of $L$ in degree $\ell_m$ is zero. -/
theorem overFunctor_map_truncι_comp_d (m : ι) (k : ℤ) (hk : k = ℓ m) :
    (SheafOfModules.overFunctor R (V m)).map (truncι K hV hX k) ≫
      (SheafOfModules.overFunctor R (V m)).map (K.d k (k + 1)) = 0 := by
  have he : (SheafOfModules.overFunctor R (V m)).map
      (proj K hV hX (k + 1) (· = k)) = 𝟙 _ := by
    rw [overFunctor_map_proj, ite_eq_left hk.symm]
  rw [← Category.comp_id ((SheafOfModules.overFunctor R (V m)).map (K.d k (k + 1))),
    ← he, ← Functor.map_comp, ← Functor.map_comp, truncι_d_proj, Functor.map_zero]

/-- If $F$ is left exact and $F(f) = 0$, then $F(\ker f) \to F(\mathcal M)$ is an isomorphism. -/
private theorem isIso_map_kernel_ι {A B : Type*} [Category* A] [Category* B] [HasZeroMorphisms A]
    [HasZeroMorphisms B] (F : A ⥤ B) [F.PreservesZeroMorphisms] [PreservesFiniteLimits F] {M N : A}
    (f : M ⟶ N) [HasKernel f] (h : F.map f = 0) : IsIso (F.map (kernel.ι f)) :=
  KernelFork.IsLimit.isIso_ι _ (KernelFork.mapIsLimit _ (kernelIsKernel f) F) h

/-- For $k \leq \ell_m$ every section of $K^k|_{V_m}$ vanishes on the $V_i$ with $\ell_i < k$. -/
theorem isIso_overFunctor_map_kernel_ι_proj (m : ι) (k : ℤ) (hk : k ≤ ℓ m) :
    IsIso ((SheafOfModules.overFunctor R (V m)).map (kernel.ι (proj K hV hX k (· < k)))) := by
  have := LocalCokernel.overFunctor_preservesFiniteLimits (R := R) (V m)
  exact isIso_map_kernel_ι _ _ (by rw [overFunctor_map_proj, ite_eq_right (by lia)])

/-- For $k < \ell_m$ the inclusion $L^k \to K^k$ is an isomorphism on $V_m$. -/
theorem isIso_overFunctor_map_truncι (m : ι) (k : ℤ) (hk : k < ℓ m) :
    IsIso ((SheafOfModules.overFunctor R (V m)).map (truncι K hV hX k)) := by
  have := LocalCokernel.overFunctor_preservesFiniteLimits (R := R) (V m)
  have := isIso_overFunctor_map_kernel_ι_proj K hV hX m k hk.le
  have : IsIso ((SheafOfModules.overFunctor R (V m)).map
      (kernel.ι (kernel.ι (proj K hV hX k (· < k)) ≫ K.d k (k + 1) ≫
        proj K hV hX (k + 1) (· = k)))) :=
    isIso_map_kernel_ι _ _ (by
      rw [Functor.map_comp, Functor.map_comp, overFunctor_map_proj, ite_eq_right (by lia),
        comp_zero, comp_zero])
  rw [truncι, Functor.map_comp]
  infer_instance

/-- For $k > \ell_m$ the term $L^k$ vanishes on $V_m$. -/
theorem isZero_overFunctor_obj_truncX (m : ι) (k : ℤ) (hk : ℓ m < k) :
    IsZero ((SheafOfModules.overFunctor R (V m)).obj (truncX K hV hX k)) := by
  have := LocalCokernel.overFunctor_preservesFiniteLimits.{_, _, u} (R := R) (V m)
  have h := (SheafOfModules.overFunctor R (V m)).congr_map
    (kernel.condition (proj K hV hX k (· < k)))
  rw [Functor.map_comp, overFunctor_map_proj, ite_eq_left hk, Category.comp_id,
    Functor.map_zero] at h
  exact IsZero.of_mono_eq_zero ((SheafOfModules.overFunctor R (V m)).map (truncι K hV hX k))
    (by rw [truncι, Functor.map_comp, h, comp_zero])

/-- On $V_m$ the term of $L$ in degree $\ell_m$ is the kernel of the differential of $K$. -/
def isLimitOverFunctorMapTruncι (m : ι) (k : ℤ) (hk : k = ℓ m) :
    IsLimit (KernelFork.ofι ((SheafOfModules.overFunctor R (V m)).map (truncι K hV hX k))
      (overFunctor_map_truncι_comp_d K hV hX m k hk)) :=
  haveI := LocalCokernel.overFunctor_preservesFiniteLimits (R := R) (V m)
  haveI := isIso_overFunctor_map_kernel_ι_proj K hV hX m k hk.le
  let F := SheafOfModules.overFunctor R (V m)
  let e := asIso (F.map (kernel.ι (proj K hV hX k (· < k))))
  have he : F.map (kernel.ι (proj K hV hX k (· < k)) ≫ K.d k (k + 1) ≫
      proj K hV hX (k + 1) (· = k)) = e.hom ≫ F.map (K.d k (k + 1)) := by
    simp only [F, e, asIso_hom, Functor.map_comp, overFunctor_map_proj, ite_eq_left hk.symm,
      Category.comp_id]
  IsLimit.ofIsoLimit (KernelFork.isLimitOfIsLimitOfIff
    (KernelFork.mapIsLimit _ (kernelIsKernel _) F) (F.map (K.d k (k + 1))) e
    (fun W φ ↦ by rw [he])) (Fork.ext (Iso.refl _)
      ((Category.id_comp _).trans (F.map_comp (kernel.ι _) (kernel.ι _))))

end Truncation

variable [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [∀ W : Opens X, HasWeakSheafify ((Opens.grothendieckTopology X).over W) AddCommGrpCat.{u}]
  [∀ W : Opens X,
    ((Opens.grothendieckTopology X).over W).WEqualsLocallyBijective AddCommGrpCat.{u}]
  (K : CochainComplex (SheafOfModules.{u} R) ℤ) (hV : ⨆ i, V i = ⊤)
  (hX : ∀ i j k, ℓ i ≠ ℓ j → IsZero ((SheafOfModules.overFunctor R (V i ⊓ V j)).obj (K.X k)))
  (hH : ∀ i k, k ≠ ℓ i → IsZero ((SheafOfModules.overFunctor R (V i)).obj (K.homology k)))

/-- The map $L^k \to H^k(K)$ which sends a section to the class of its part on the $V_i$ with
$\ell_i \leq k$. -/
def truncProjF (k : ℤ) : truncX K hV hX k ⟶ K.homology k :=
  K.liftCycles (truncι K hV hX k ≫ proj K hV hX k (· ≤ k)) (k + 1) (by simp)
    (truncι_proj_le_d K hV hX k) ≫ K.homologyπ k

omit [∀ W : Opens X, HasWeakSheafify ((Opens.grothendieckTopology X).over W) AddCommGrpCat.{u}]
  [∀ W : Opens X,
    ((Opens.grothendieckTopology X).over W).WEqualsLocallyBijective AddCommGrpCat.{u}] in
/-- The composite $L^k \to L^{k+1} \to H^{k+1}(K)$ is zero. -/
theorem truncD_comp_truncProjF (k : ℤ) : truncD K hV hX k ≫ truncProjF K hV hX (k + 1) = 0 := by
  rw [truncProjF, HomologicalComplex.comp_liftCycles_assoc]
  exact K.liftCycles_homologyπ_eq_zero_of_boundary _ _ _
    (truncι K hV hX k ≫ proj K hV hX k (· ≤ k + 1))
    (by rw [truncD_ι_assoc, Category.assoc, d_comp_proj])

/-- The map from $L$ to the complex of the $H^k(K)$ with zero differential. -/
def truncProj : trunc K hV hX ⟶ CochainComplex.zeroDifferentialComplex fun k ↦ K.homology k where
  f := truncProjF K hV hX
  comm' := by
    rintro i j rfl
    rw [trunc_d]
    exact comp_zero.trans (truncD_comp_truncProjF K hV hX i).symm

omit [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [∀ W : Opens X,
    HasWeakSheafify ((Opens.grothendieckTopology X).over W) AddCommGrpCat.{u}] in
/-- On $V_m$ the inclusion $L \to K$ is an isomorphism on cohomology in each degree $k < \ell_m$,
where both cohomology sheaves are zero. -/
private theorem quasiIsoAt_overFunctor_truncInclusion_of_lt (m : ι) (k : ℤ) (hk : k < ℓ m)
    (hK : (((SheafOfModules.overFunctor R (V m)).mapHomologicalComplex _).obj K).ExactAt k) :
    QuasiIsoAt (((SheafOfModules.overFunctor R (V m)).mapHomologicalComplex
      (ComplexShape.up ℤ)).map (truncInclusion K hV hX)) k := by
  rw [quasiIsoAt_iff_exactAt' _ k hK,
    HomologicalComplex.exactAt_iff' _ (k - 1) k (k + 1) (by simp) (by simp)]
  let φ := (HomologicalComplex.shortComplexFunctor' _ _ (k - 1) k (k + 1)).map
    (((SheafOfModules.overFunctor R (V m)).mapHomologicalComplex (ComplexShape.up ℤ)).map
      (truncInclusion K hV hX))
  have : IsIso φ.τ₁ := isIso_overFunctor_map_truncι K hV hX m (k - 1) (by lia)
  have : IsIso φ.τ₂ := isIso_overFunctor_map_truncι K hV hX m k hk
  have : Mono φ.τ₃ := (SheafOfModules.overFunctor R (V m)).map_mono (truncι K hV hX (k + 1))
  rw [ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ,
    ← HomologicalComplex.exactAt_iff' _ (k - 1) k (k + 1) (by simp) (by simp)]
  exact hK

include hH in
/-- The inclusion $L \to K$ is a quasi-isomorphism. -/
theorem quasiIso_truncInclusion : QuasiIso (truncInclusion K hV hX) := by
  refine quasiIso_of_coversTop ((Opens.coversTop_iff _ V).2 hV) _ fun m ↦ ?_
  let F := SheafOfModules.overFunctor R (V m)
  have : F.PreservesHomology := preservesHomology_overFunctor (R := R) (V m)
  have hK : ∀ k, k ≠ ℓ m → ((F.mapHomologicalComplex _).obj K).ExactAt k := fun k hk ↦ by
    rw [HomologicalComplex.exactAt_iff, ShortComplex.exact_iff_isZero_homology]
    exact IsZero.of_iso (hH m k hk) ((K.sc k).mapHomologyIso F)
  rw [quasiIso_iff]
  intro k
  rcases lt_trichotomy k (ℓ m) with hk | hk | hk
  · exact quasiIsoAt_overFunctor_truncInclusion_of_lt K hV hX m k hk (hK k hk.ne)
  · rw [quasiIsoAt_iff' _ (k - 1) k (k + 1) (by simp) (by simp), ShortComplex.quasiIso_iff]
    have := isIso_overFunctor_map_truncι K hV hX m (k - 1) (by lia)
    exact ShortComplex.isIso_homologyMap_of_isLimit _
      (inferInstanceAs (Epi (F.map (truncι K hV hX (k - 1)))))
      ((isZero_overFunctor_obj_truncX K hV hX m (k + 1) (by lia)).eq_of_tgt _ _)
      (isLimitOverFunctorMapTruncι K hV hX m k hk)
  · rw [quasiIsoAt_iff_exactAt' _ k (hK k hk.ne')]
    exact HomologicalComplex.ExactAt.of_isZero (isZero_overFunctor_obj_truncX K hV hX m k hk)

include hH in
/-- The map from $L$ to the complex of the $H^k(K)$ is a quasi-isomorphism. -/
theorem quasiIso_truncProj : QuasiIso (truncProj K hV hX) := by
  have := quasiIso_truncInclusion K hV hX hH
  refine CochainComplex.quasiIso_of_iCycles_comp_eq (truncInclusion K hV hX) (truncProj K hV hX)
    (CochainComplex.zeroDifferentialComplex_d _) (fun k ↦ Iso.refl (K.homology k)) fun k ↦ ?_
  refine hom_ext_of_coversTop ((Opens.coversTop_iff _ V).2 hV) fun m ↦ ?_
  let F := SheafOfModules.overFunctor R (V m)
  have : PreservesFiniteLimits F := LocalCokernel.overFunctor_preservesFiniteLimits (R := R) (V m)
  by_cases hk : k < ℓ m
  · exact (hH m k hk.ne).eq_of_tgt _ _
  have he : F.map (proj K hV hX k (· ≤ k)) = 𝟙 _ := by
    rw [overFunctor_map_proj, ite_eq_left (by lia)]
  have hd : ((truncInclusion K hV hX).f k ≫ proj K hV hX k (· ≤ k)) ≫ K.d k (k + 1) = 0 :=
    truncι_proj_le_d K hV hX k
  change F.map ((trunc K hV hX).iCycles k ≫ K.liftCycles ((truncInclusion K hV hX).f k ≫
    proj K hV hX k (· ≤ k)) (k + 1) (by simp) hd ≫ K.homologyπ k) =
      F.map (HomologicalComplex.cyclesMap (truncInclusion K hV hX) k ≫ K.homologyπ k ≫ 𝟙 _)
  rw [Category.comp_id, ← Category.assoc, F.map_comp, F.map_comp _ (K.homologyπ k)]
  congr 1
  rw [← cancel_mono (F.map (K.iCycles k)), ← F.map_comp, ← F.map_comp, Category.assoc,
    HomologicalComplex.liftCycles_i, HomologicalComplex.cyclesMap_i, ← Category.assoc,
    F.map_comp _ (proj K hV hX k (· ≤ k)), he, Category.comp_id]

end LocallyConcentrated

end Space

/-- Let $X = \bigcup_i V_i$ be an open covering, $\ell_i$ integers and $K$ a complex of sheaves of
$R$-modules.  If $H^k(K)|_{V_i} = 0$ for $k \neq \ell_i$, and the terms of $K$ vanish on $V_i \cap
V_j$ whenever $\ell_i \neq \ell_j$, then $K$ is isomorphic in the derived category to the complex of
its cohomology sheaves with zero differential. -/
theorem nonempty_iso_zeroDifferentialComplex_homology_of_cover {X : TopCat.{u}}
    (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u})
    [HasDerivedCategory.{w} (SheafOfModules.{u} R)]
    [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}]
    [(Opens.grothendieckTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}]
    [∀ W : Opens X, HasWeakSheafify ((Opens.grothendieckTopology X).over W) AddCommGrpCat.{u}]
    [∀ W : Opens X,
      ((Opens.grothendieckTopology X).over W).WEqualsLocallyBijective AddCommGrpCat.{u}]
    (K : CochainComplex (SheafOfModules.{u} R) ℤ) {ι : Type*} (V : ι → Opens X)
    (hV : (⨆ i, V i) = ⊤) (ℓ : ι → ℤ)
    (hH : ∀ i k, k ≠ ℓ i → IsZero ((SheafOfModules.overFunctor R (V i)).obj (K.homology k)))
    (hX : ∀ i j k, ℓ i ≠ ℓ j →
      IsZero ((SheafOfModules.overFunctor R (V i ⊓ V j)).obj (K.X k))) :
    Nonempty (DerivedCategory.Q.obj K ≅
      DerivedCategory.Q.obj (CochainComplex.zeroDifferentialComplex fun k ↦ K.homology k)) := by
  have : IsIso (DerivedCategory.Q.map (LocallyConcentrated.truncInclusion K hV hX)) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).2
      (LocallyConcentrated.quasiIso_truncInclusion K hV hX hH)
  have : IsIso (DerivedCategory.Q.map (LocallyConcentrated.truncProj K hV hX)) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).2
      (LocallyConcentrated.quasiIso_truncProj K hV hX hH)
  exact ⟨(asIso (DerivedCategory.Q.map (LocallyConcentrated.truncInclusion K hV hX))).symm ≪≫
    asIso (DerivedCategory.Q.map (LocallyConcentrated.truncProj K hV hX))⟩

end DCAG.SheafOfModules
