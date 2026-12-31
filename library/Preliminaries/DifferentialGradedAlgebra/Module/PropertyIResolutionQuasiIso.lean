/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/DifferentialGraded/Module/PropertyIResolutionQuasiIso.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Homology.HomologySequence
public import Preliminaries.DifferentialGradedAlgebra.Module.CochainComplex
public import Preliminaries.DifferentialGradedAlgebra.Module.PropertyIResolution
public import Preliminaries.CommutativeAlgebra.DirectSum.ParityOperator
public import Preliminaries.DerivedCategories.DoubleComplexesOfModules
public import Preliminaries.Tags.StacksAttribute

/-!
# The resolution with property (I) is a quasi-isomorphism

Let `(A, d)` be a differential graded algebra and `M` a right differential graded `A`-module. The
injections of `DifferentialGradedModule.exists_dual_injection` give a tower `I₀ → I₁ → ⋯` and a
homomorphism from `M` to its totalization `I`. It is a quasi-isomorphism.

The complex underlying `I` is the product total complex of the double complex `K^{p,q} = Iₚ^q`. By
`HomologicalComplex₂.quasiIso_toProductTotal` it is enough that `0 → M^• → I₀^• → I₁^• → ⋯` and the
sequences of the cokernels of the differentials are exact.

## Main definitions

* `DifferentialGradedModule.towerDouble`: the double complex of a tower
* `DifferentialGradedModule.towerTotalProductTotalIso`: the totalization as a product total complex

## Main results

* `DifferentialGradedModule.acyclic_augment_resolution`: the complex `0 → M^• → I₀^• → I₁^• → ⋯` is
  exact
* `DifferentialGradedModule.acyclic_opcycles_augment_resolution`: so are the complexes of cokernels
* `DifferentialGradedModule.quasiIso_resolutionAug`: the homomorphism `M ⟶ I` is a quasi-isomorphism

## References

* [Stacks Project, Tag 09KU](https://stacks.math.columbia.edu/tag/09KU)
* [Stacks Project, Tag 09J0](https://stacks.math.columbia.edu/tag/09J0)
-/

@[expose] public noncomputable section

open CategoryTheory

universe u

attribute [local implicit_reducible] DifferentialGradedModule.toCochainComplex
  DifferentialGradedModule.resolutionModule DifferentialGradedModule.resolutionI
  DifferentialGradedModule.resolutionφ DifferentialGradedModule.resolutionMap
  DifferentialGradedModule.resolutionTotal HomologicalComplex₂.productTotalX

namespace DifferentialGradedModule

variable {R : Type u} [CommRing R] {A : DifferentialGradedAlgebra.{u, u} R}

/-- The degree-`q` component of `d y` is `d` of the degree-`(q - 1)` component of `y`: the
differential is a grading-preserving map into the once-shifted module, so it commutes with
taking graded components up to the shift. -/
theorem gradedProjection_d (N : DifferentialGradedModule.{u, u, u} A) (q : ℤ) (y : N.M) :
    DirectSum.gradedProjection N.grading q (N.d y)
      = N.d (DirectSum.gradedProjection N.grading (q - 1) y) := by
  induction y using DirectSum.Decomposition.inductionOn N.grading with
  | zero => simp
  | @homogeneous m y =>
      have hdy : N.d (y : N.M) ∈ N.grading (m + 1) := N.d_mem m _ y.2
      by_cases h : m = q - 1
      · subst h
        rw [DirectSum.gradedProjection_of_mem_same N.grading y.2,
          DirectSum.gradedProjection_of_mem_same N.grading
            (show N.d (y : N.M) ∈ N.grading q from by simpa using hdy)]
      · rw [DirectSum.gradedProjection_of_mem_ne N.grading y.2 h,
          DirectSum.gradedProjection_of_mem_ne N.grading hdy (by lia), map_zero]
  | add a b ha hb => simp only [map_add, ha, hb]

/-- A homogeneous boundary of degree `q` is the differential of a homogeneous element of degree
`q - 1`. -/
theorem exists_mem_grading_eq_d (N : DifferentialGradedModule.{u, u, u} A) {q : ℤ} {x : N.M}
    (hx : x ∈ N.grading q) {y : N.M} (hy : N.d y = x) :
    ∃ y' ∈ N.grading (q - 1), N.d y' = x := by
  refine ⟨DirectSum.gradedProjection N.grading (q - 1) y,
    DirectSum.gradedProjection_mem _ _ _, ?_⟩
  rw [← gradedProjection_d, hy, DirectSum.gradedProjection_of_mem_same N.grading hx]

/-- A homogeneous element in the image of a homomorphism is the image of a homogeneous element of
the same degree. -/
theorem Hom.exists_mem_grading_of_mem_range {M N : DifferentialGradedModule.{u, u, u} A} (f : Hom M
  N)
    {n : ℤ} {y : N.M} (hy : y ∈ N.grading n) (hyr : ∃ x, f.toFun x = y) :
    ∃ x ∈ M.grading n, f.toFun x = y := by
  obtain ⟨x, rfl⟩ := hyr
  refine ⟨(DirectSum.decompose M.grading x n : M.M), SetLike.coe_mem _, ?_⟩
  rw [← DirectSum.coe_decompose_apply_map M.grading N.grading f.toFun
    (fun i z hz ↦ f.map_grading i z hz) x n,
    DirectSum.decompose_of_mem_same N.grading hy]

/-- The projection to the cokernel is surjective in each degree. -/
theorem Hom.exists_mem_grading_cokernelπ {M N : DifferentialGradedModule.{u, u, u} A} (f : Hom M N)
    {n : ℤ} {z : (Hom.cokernelObj f).M} (hz : z ∈ (Hom.cokernelObj f).grading n) :
    ∃ y ∈ N.grading n, (Hom.cokernelπ f).toFun y = z := by
  obtain ⟨y, hyN, rfl⟩ := hz
  exact ⟨y, hyN, rfl⟩

section Tower

variable (J : ℕ → DifferentialGradedModule.{u, u, u} A) (g : ∀ i, J i ⟶ J (i + 1))
  (hg : ∀ (i : ℕ) (x : (J i).M), (g (i + 1)).toFun ((g i).toFun x) = 0)

/-- The double complex `K^{p,q} = Jₚ^q` of a tower `J₀ → J₁ → ⋯` with `g_{i+1} ∘ gᵢ = 0`. -/
@[implicit_reducible]
def towerDouble :
    HomologicalComplex₂ (ModuleCat.{u} R) (ComplexShape.up ℕ) (ComplexShape.up ℤ) :=
  CochainComplex.of (fun p ↦ (forgetToCochainComplex A).obj (J p))
    (fun p ↦ (forgetToCochainComplex A).map (g p))
    (fun p ↦ by
      rw [← (forgetToCochainComplex A).map_comp,
        show g p ≫ g (p + 1) = 0 from by
          apply Hom.ext; apply LinearMap.ext; intro x; exact hg p x,
        Functor.map_zero])

/-- The `p`-th differential of the double complex of a tower is the cochain map underlying
`gₚ`. -/
theorem towerDouble_d (p : ℕ) : (towerDouble J g hg).d p (p + 1) = (g p).toCochainMap :=
  CochainComplex.of_d (fun p ↦ (forgetToCochainComplex A).obj (J p))
    (fun p ↦ (forgetToCochainComplex A).map (g p)) p

/-- The double complex of abelian groups underlying the double complex of a tower. -/
abbrev towerDoubleAb : HomologicalComplex₂ AddCommGrpCat.{u}
    (ComplexShape.up ℕ) (ComplexShape.up ℤ) :=
  (HomologicalComplex₂.forget₂AddCommGrpCat.{u} R).obj (towerDouble J g hg)

/-- The vertical differential of the double complex of a tower is the differential of `Jₚ`. -/
theorem towerDoubleAb_X_d_apply (p : ℕ) (q : ℤ) (y : (J p).grading q) :
    ((towerDoubleAb J g hg).X p).d q (q + 1) y = (J p).gradedDifferential q y := by
  have hd : ((towerDoubleAb J g hg).X p).d q (q + 1)
      = (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u}).map
          (ModuleCat.ofHom ((J p).gradedDifferential q)) := by
    rw [show ((towerDoubleAb J g hg).X p).d q (q + 1)
        = (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u}).map
            ((J p).toCochainComplex.d q (q + 1)) from rfl, toCochainComplex_d]
  exact ConcreteCategory.congr_hom hd _

/-- The horizontal differential of the double complex of a tower is `gₚ`. -/
theorem towerDoubleAb_d_f_apply (p : ℕ) (q : ℤ) (y : (J p).grading q) :
    ((towerDoubleAb J g hg).d p (p + 1)).f q y = (g p).gradedMap q y := by
  have hd : (towerDoubleAb J g hg).d p (p + 1)
      = (CochainComplex.forget₂AddCommGrpCat.{u} R).map (g p).toCochainMap := by
    rw [show (towerDoubleAb J g hg).d p (p + 1)
        = (CochainComplex.forget₂AddCommGrpCat.{u} R).map ((towerDouble J g hg).d p (p + 1))
          from rfl, towerDouble_d]
  exact ConcreteCategory.congr_hom (congrArg (HomologicalComplex.Hom.f · q) hd) y

/-- A homogeneous element of degree `n` of the totalization as an element of `∏_{p + q = n} Jₚ^q`.
-/
def towerTotalPi (n : ℤ) (x : (towerTotal J 0 g hg).grading n) :
    ∀ i : {pq : ℕ × ℤ // (pq.1 : ℤ) + pq.2 = n}, (J i.1.1).grading i.1.2 :=
  fun i ↦ ⟨towerTotal.π J 0 g hg i.1.1 x.val, by
    have h := (towerTotal.mem_grading_iff J 0 g hg x.val).1 x.property i.1.1
    have hi := i.2
    rwa [show n - (0 + (i.1.1 : ℤ)) = i.1.2 from by lia] at h⟩

/-- The `(p, q)`-component of `towerTotalPi` is the `p`-th component of the element. -/
@[simp] theorem towerTotalPi_val (n : ℤ) (x : (towerTotal J 0 g hg).grading n)
    (i : {pq : ℕ × ℤ // (pq.1 : ℤ) + pq.2 = n}) :
    ((towerTotalPi J g hg n x i : (J i.1.1).grading i.1.2) : (J i.1.1).M)
      = towerTotal.π J 0 g hg i.1.1 x.val := rfl

/-- `towerTotalPi` is additive. -/
def towerTotalPiHom (n : ℤ) : (towerTotal J 0 g hg).grading n →+
    (∀ i : {pq : ℕ × ℤ // (pq.1 : ℤ) + pq.2 = n}, (J i.1.1).grading i.1.2) where
  toFun := towerTotalPi J g hg n
  map_zero' := by funext i; exact Subtype.ext (map_zero _)
  map_add' x y := by funext i; exact Subtype.ext (map_add _ _ _)

/-- A homogeneous element of the totalization is determined by its components. -/
theorem towerTotalPi_injective (n : ℤ) : Function.Injective (towerTotalPi J g hg n) := by
  intro x y h
  refine Subtype.ext (towerTotal.eq_of_π_eq J 0 g hg fun i ↦ ?_)
  exact congrArg Subtype.val (congrFun h ⟨(i, n - i), by lia⟩)

/-- Every point of `Tot_π^n(K)` is the family of components of a homogeneous element of degree
`n` of the totalization. -/
theorem towerTotalPi_surjective (n : ℤ) : Function.Surjective (towerTotalPi J g hg n) := by
  intro y
  obtain ⟨z, hz, hzq⟩ := towerTotal.exists_mem_grading J 0 g hg n
    (fun i ↦ (y ⟨(i, n - i), by lia⟩).val)
    (fun i ↦ by
      have := (y ⟨(i, n - i), by lia⟩).property
      rwa [show n - (0 + (i : ℤ)) = n - (i : ℤ) from by lia])
  refine ⟨⟨z, hz⟩, ?_⟩
  funext i
  obtain ⟨⟨p, q⟩, hpq⟩ := i
  obtain rfl : q = n - (p : ℤ) := by lia
  exact Subtype.ext (hzq p)

/-- The degree-`n` part of the totalization is `Tot_π^n(K) = ∏_{p + q = n} Jₚ^q`. -/
def towerTotalGradingEquiv (n : ℤ) : (towerTotal J 0 g hg).grading n ≃+
    (∀ i : {pq : ℕ × ℤ // (pq.1 : ℤ) + pq.2 = n}, (J i.1.1).grading i.1.2) :=
  AddEquiv.ofBijective (towerTotalPiHom J g hg n)
    ⟨towerTotalPi_injective J g hg n, towerTotalPi_surjective J g hg n⟩

/-- The degree-`n` part of the totalization, as an isomorphism of abelian groups onto the
degree-`n` part of `Tot_π(K)`. -/
def towerTotalGradingIsoAb (n : ℤ) :
    ((CochainComplex.forget₂AddCommGrpCat.{u} R).obj
      ((forgetToCochainComplex A).obj (towerTotal J 0 g hg))).X n ≅
      (towerDoubleAb J g hg).productTotal.X n :=
  AddEquiv.toAddCommGrpIso (towerTotalGradingEquiv J g hg n)

/-- The differential of the totalization is the differential of the product total complex. -/
theorem productTotalD_towerTotalPi (n : ℤ) (x : (towerTotal J 0 g hg).grading n)
    (i : {pq : ℕ × ℤ // (pq.1 : ℤ) + pq.2 = n + 1}) :
    (towerDoubleAb J g hg).productTotalD n (towerTotalPi J g hg n x) i
      = towerTotalPi J g hg (n + 1) ((towerTotal J 0 g hg).gradedDifferential n x) i := by
  obtain ⟨⟨p, q⟩, h⟩ := i
  refine Subtype.ext ?_
  rcases p with _ | p
  · obtain rfl : q = n + 1 := by push_cast at h; lia
    rw [HomologicalComplex₂.productTotalD_apply_zero_left (q' := n) (hq := by lia)
      (h := h) (h' := by lia), towerDoubleAb_X_d_apply]
    simp only [towerTotalPi_val, gradedDifferential_apply]
    rw [towerTotal.π_d_zero]
    simp
  · obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by lia⟩
    rw [HomologicalComplex₂.productTotalD_apply_succ (q' := q') (hq := rfl) (h := h)
      (h' := by push_cast at h ⊢; lia), towerDoubleAb_d_f_apply, towerDoubleAb_X_d_apply]
    change (((g p).gradedMap (q' + 1)
          (towerTotalPi J g hg n x ⟨(p, q' + 1), by push_cast at h ⊢; lia⟩)
        + (-1 : ℤ) ^ (p + 1) • (J (p + 1)).gradedDifferential q'
            (towerTotalPi J g hg n x ⟨(p + 1, q'), by push_cast at h ⊢; lia⟩) :
        (J (p + 1)).grading (q' + 1)) : (J (p + 1)).M) = _
    simp only [AddMemClass.coe_add, AddSubgroupClass.coe_zsmul, towerTotalPi_val,
      gradedDifferential_apply, Hom.gradedMap_apply]
    rw [towerTotal.π_d_succ, zero_add, Int.coe_negOnePow_natCast]

/-- The complex underlying the totalization of a tower is the product total complex of its double
complex. -/
def towerTotalProductTotalIso :
    (CochainComplex.forget₂AddCommGrpCat.{u} R).obj
        ((forgetToCochainComplex A).obj (towerTotal J 0 g hg)) ≅
      (towerDoubleAb J g hg).productTotal :=
  HomologicalComplex.Hom.isoOfComponents (towerTotalGradingIsoAb J g hg) (by
    intro i j hij
    obtain rfl : i + 1 = j := hij
    rw [HomologicalComplex₂.productTotal_d,
      show ((CochainComplex.forget₂AddCommGrpCat.{u} R).obj
          ((forgetToCochainComplex A).obj (towerTotal J 0 g hg))).d i (i + 1)
        = (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u}).map
            (ModuleCat.ofHom ((towerTotal J 0 g hg).gradedDifferential i)) from by
        rw [← toCochainComplex_d]; rfl]
    ext x
    funext k
    exact productTotalD_towerTotalPi J g hg i x k)

variable (N : DifferentialGradedModule.{u, u, u} A) (a : N ⟶ towerTotal J 0 g hg) (b : N ⟶ J 0)

/-- Let `f` be a homomorphism into the totalization with zeroth component `b` and other components
zero. The `(p, q)`-component of `f x` is `b x` for `p = 0` and zero otherwise. -/
theorem towerTotalPi_gradedMap
    (h0 : ∀ x : N.M, towerTotal.π J 0 g hg 0 (a.toFun x) = b.toFun x)
    (hs : ∀ (i : ℕ) (x : N.M), towerTotal.π J 0 g hg (i + 1) (a.toFun x) = 0)
    (n : ℤ) (x : N.grading n) (i : {pq : ℕ × ℤ // (pq.1 : ℤ) + pq.2 = n}) :
    towerTotalPi J g hg n (a.gradedMap n x) i
      = HomologicalComplex₂.toProductTotalComp
          (K := (HomologicalComplex₂.forget₂AddCommGrpCat.{u} R).obj (towerDouble J g hg))
          ((CochainComplex.forget₂AddCommGrpCat.{u} R).map ((forgetToCochainComplex A).map b))
          n x i.1.1 i.1.2 i.2 := by
  obtain ⟨⟨p, q⟩, h⟩ := i
  rcases p with _ | p
  · obtain rfl : q = n := by push_cast at h; lia
    refine Subtype.ext ?_
    rw [HomologicalComplex₂.toProductTotalComp_zero_left, towerTotalPi_val]
    exact (h0 x.val).trans rfl
  · refine Subtype.ext ?_
    rw [HomologicalComplex₂.toProductTotalComp_succ, towerTotalPi_val]
    exact (hs p x.val).trans (ZeroMemClass.coe_zero _).symm

/-- A homomorphism into the totalization with zeroth component `b` and other components zero
corresponds to the canonical map into the product total complex. -/
theorem toProductTotal_towerTotal
    (h0 : ∀ x : N.M, towerTotal.π J 0 g hg 0 (a.toFun x) = b.toFun x)
    (hs : ∀ (i : ℕ) (x : N.M), towerTotal.π J 0 g hg (i + 1) (a.toFun x) = 0)
    (w : (forgetToCochainComplex A).map b ≫ (towerDouble J g hg).d 0 1 = 0) :
    (CochainComplex.forget₂AddCommGrpCat.{u} R).map ((forgetToCochainComplex A).map a)
        ≫ (towerTotalProductTotalIso J g hg).hom
      = HomologicalComplex₂.toProductTotal
          (K := (HomologicalComplex₂.forget₂AddCommGrpCat.{u} R).obj (towerDouble J g hg))
          ((CochainComplex.forget₂AddCommGrpCat.{u} R).map ((forgetToCochainComplex A).map b))
          (HomologicalComplex₂.forget₂AddCommGrpCat_w _ w) := by
  ext n x
  funext i
  exact towerTotalPi_gradedMap J g hg N a b h0 hs n x i

end Tower

section Opcycles

/-- The projection to the opcycles in degree `q` is surjective. -/
theorem pOpcycles_surjective (N : DifferentialGradedModule.{u, u, u} A) (q : ℤ) :
    Function.Surjective (((forgetToCochainComplex A).obj N).pOpcycles q) := by
  rw [← ModuleCat.epi_iff_surjective]
  infer_instance

/-- An element in the image of a differential of the underlying complex is in the image of the
differential of the module. -/
theorem exists_eq_d_of_d_apply (N : DifferentialGradedModule.{u, u, u} A) (m q : ℤ)
    (v : N.grading m) (y : N.grading q)
    (h : ((forgetToCochainComplex A).obj N).d m q v = y) :
    ∃ w : N.M, N.d w = (y : N.M) := by
  by_cases hmq : m + 1 = q
  · subst hmq
    rw [show ((forgetToCochainComplex A).obj N).d m (m + 1)
      = ModuleCat.ofHom (N.gradedDifferential m) from toCochainComplex_d N m] at h
    exact ⟨(v : N.M), congrArg Subtype.val h⟩
  · rw [((forgetToCochainComplex A).obj N).shape m q hmq] at h
    refine ⟨0, ?_⟩
    have h0 : (y : N.M) = 0 := by
      have hv := congrArg Subtype.val h.symm
      simpa using hv
    rw [map_zero, h0]

/-- A homogeneous element whose class in the opcycles vanishes is a boundary. -/
theorem exists_eq_d_of_pOpcycles_eq_zero (N : DifferentialGradedModule.{u, u, u} A) (q : ℤ)
    (y : N.grading q)
    (h : ((forgetToCochainComplex A).obj N).pOpcycles q y = 0) :
    ∃ w : N.M, N.d w = (y : N.M) := by
  have h2 := (CategoryTheory.ShortComplex.moduleCat_pOpcycles_eq_zero_iff
    (((forgetToCochainComplex A).obj N).sc q) y).1 h
  obtain ⟨v, hv⟩ := h2
  exact exists_eq_d_of_d_apply N _ q v y hv

/-- The class of a boundary in the opcycles vanishes. -/
theorem pOpcycles_eq_zero_of_eq_d (N : DifferentialGradedModule.{u, u, u} A) (q' q : ℤ) (hq : q' + 1
  = q)
    (y : N.grading q) (w : N.M) (hw : w ∈ N.grading q') (hwy : N.d w = (y : N.M)) :
    ((forgetToCochainComplex A).obj N).pOpcycles q y = 0 := by
  subst hq
  have hd : ((forgetToCochainComplex A).obj N).d q' (q' + 1) ⟨w, hw⟩ = y := by
    rw [show ((forgetToCochainComplex A).obj N).d q' (q' + 1)
      = ModuleCat.ofHom (N.gradedDifferential q') from toCochainComplex_d N q']
    exact Subtype.ext hwy
  rw [← hd]
  exact ConcreteCategory.congr_hom
    (HomologicalComplex.d_pOpcycles ((forgetToCochainComplex A).obj N) q' (q' + 1)) ⟨w, hw⟩

/-- Naturality of the projection onto the opcycles, elementwise. -/
theorem opcyclesMap_pOpcycles {N N' : DifferentialGradedModule.{u, u, u} A} (h : N ⟶ N') (q : ℤ)
    (y : N.grading q) :
    HomologicalComplex.opcyclesMap ((forgetToCochainComplex A).map h) q
        (((forgetToCochainComplex A).obj N).pOpcycles q y)
      = ((forgetToCochainComplex A).obj N').pOpcycles q (h.gradedMap q y) := by
  exact ConcreteCategory.congr_hom
    (HomologicalComplex.p_opcyclesMap ((forgetToCochainComplex A).map h) q) y

/-- The kernel of the projection onto a cokernel is the image. -/
theorem Hom.cokernelπ_eq_zero_iff {M N : DifferentialGradedModule.{u, u, u} A} (f : Hom M N) (y :
  N.M) :
    (Hom.cokernelπ f).toFun y = 0 ↔ ∃ x, f.toFun x = y := by
  rw [Hom.cokernelπ_toFun_apply, Submodule.Quotient.mk_eq_zero]
  exact Iff.rfl

end Opcycles

section Resolution

variable (M : DifferentialGradedModule.{u, u, u} A)

/-- The homomorphism `M ⟶ I₀`. -/
def resolutionAug₀ : M ⟶ resolutionI M 0 where
  toFun := resolutionφ₀ M
  map_smul := resolutionφ₀_smul M
  map_grading := resolutionφ₀_grading M
  map_d := LinearMap.ext (resolutionφ₀_d M)

/-- The map `Mₚ → Iₚ` is injective. -/
theorem resolutionφ_injective (p : ℕ) : Function.Injective (resolutionφ M p).toFun :=
  (dualResolutionStep (resolutionModule M p)).injective

/-- The `p`-th transition map of the resolution tower is the projection onto the cokernel of `φₚ`
followed by the injection `φ_{p+1}`. -/
private theorem resolutionMap_toFun_apply (p : ℕ) (y : (resolutionI M p).M) :
    (resolutionMap M p).toFun y
      = (resolutionφ M (p + 1)).toFun ((Hom.cokernelπ (resolutionφ M p)).toFun y) := rfl

/-- The kernel of `Iₚ → I_{p+1}` is the image of `Mₚ → Iₚ`. -/
theorem resolutionMap_eq_zero_iff (p : ℕ) (y : (resolutionI M p).M) :
    (resolutionMap M p).toFun y = 0 ↔ ∃ x, (resolutionφ M p).toFun x = y := by
  rw [resolutionMap_toFun_apply]
  refine ⟨fun h ↦ ((resolutionφ M p).cokernelπ_eq_zero_iff y).1
    (resolutionφ_injective M (p + 1) (by rw [h, map_zero])), ?_⟩
  rintro ⟨x, rfl⟩
  rw [((resolutionφ M p).cokernelπ_eq_zero_iff _).2 ⟨x, rfl⟩, map_zero]

/-- Exactness of `M → I₀ → I₁` in each degree: a homogeneous element of `I₀` killed by `f₀` is
the image of a homogeneous element of `M`. -/
theorem exists_mem_grading_resolutionφ₀ (n : ℤ) (y : (resolutionI M 0).M)
    (hy : y ∈ (resolutionI M 0).grading n) (h : (resolutionMap M 0).toFun y = 0) :
    ∃ x ∈ M.grading n, resolutionφ₀ M x = y :=
  (resolutionφ M 0).exists_mem_grading_of_mem_range hy
    ((resolutionMap_eq_zero_iff M 0 y).1 h)

/-- A homogeneous element of the kernel of `I_{p+1} → I_{p+2}` is the image of a homogeneous element
of `Iₚ`. -/
theorem exists_mem_grading_resolutionMap (p : ℕ) (n : ℤ) (y : (resolutionI M (p + 1)).M)
    (hy : y ∈ (resolutionI M (p + 1)).grading n) (h : (resolutionMap M (p + 1)).toFun y = 0) :
    ∃ z ∈ (resolutionI M p).grading n, (resolutionMap M p).toFun z = y := by
  obtain ⟨x, hx, hxy⟩ := (resolutionφ M (p + 1)).exists_mem_grading_of_mem_range hy
    ((resolutionMap_eq_zero_iff M (p + 1) y).1 h)
  obtain ⟨z, hz, hzx⟩ := (resolutionφ M p).exists_mem_grading_cokernelπ (n := n) hx
  refine ⟨z, hz, ?_⟩
  rw [resolutionMap_toFun_apply, hzx, hxy]

/-- The double complex `K^{p,q} = Iₚ^q`. -/
@[implicit_reducible]
def resolutionDouble :
    HomologicalComplex₂ (ModuleCat.{u} R) (ComplexShape.up ℕ) (ComplexShape.up ℤ) :=
  towerDouble (resolutionI M) (resolutionMap M) (resolutionMap_resolutionMap M)

/-- The `p`-th differential of the double complex of the resolution tower is `fₚ`. -/
theorem resolutionDouble_d_eq (p : ℕ) :
    (resolutionDouble M).d p (p + 1) = (forgetToCochainComplex A).map (resolutionMap M p) :=
  towerDouble_d (resolutionI M) (resolutionMap M) (resolutionMap_resolutionMap M) p

/-- The composition `M → I₀ → I₁` is zero, so the double complex of the resolution tower can be
augmented by the injection `M ⟶ I₀`. -/
theorem resolutionAug₀_w :
    (forgetToCochainComplex A).map (resolutionAug₀ M) ≫ (resolutionDouble M).d 0 1 = 0 := by
  rw [resolutionDouble_d_eq, ← (forgetToCochainComplex A).map_comp,
    show resolutionAug₀ M ≫ resolutionMap M 0 = 0 from by
      apply Hom.ext; apply LinearMap.ext; intro x; exact resolutionMap_resolutionφ₀ M x,
    Functor.map_zero]

/-- The complex of complexes `0 → M^• → I₀^• → I₁^• → ⋯`. -/
abbrev resolutionAugmented : CochainComplex (CochainComplex (ModuleCat.{u} R) ℤ) ℕ :=
  CochainComplex.augment (resolutionDouble M)
    ((forgetToCochainComplex A).map (resolutionAug₀ M)) (resolutionAug₀_w M)

/-- The `p`-th differential of the double complex of the resolution tower computes `fₚ` on a
homogeneous element. -/
theorem resolutionDouble_d_f_apply (p : ℕ) (n : ℤ) (y : (resolutionI M p).grading n) :
    ((resolutionDouble M).d p (p + 1)).f n y = (resolutionMap M p).gradedMap n y := by
  exact ConcreteCategory.congr_hom
    (congrArg (HomologicalComplex.Hom.f · n) (resolutionDouble_d_eq ..)) y

/-- The injection `M ⟶ I₀` is injective in each degree. -/
theorem resolutionAug₀_gradedMap_eq_zero (n : ℤ) (x : M.grading n)
    (h : (resolutionAug₀ M).gradedMap n x = 0) : x = 0 := by
  refine Subtype.ext (resolutionφ₀_injective M ?_)
  have hv := congrArg Subtype.val h
  simp only [ZeroMemClass.coe_zero] at hv
  exact hv.trans (map_zero (resolutionφ₀ M)).symm

/-- Exactness of the augmented complex at `I₀`, in each degree. -/
theorem resolutionAugmented_exact_one (n : ℤ) (y : (resolutionI M 0).grading n)
    (h : (resolutionMap M 0).gradedMap n y = 0) :
    ∃ x : M.grading n, (resolutionAug₀ M).gradedMap n x = y := by
  obtain ⟨x, hx, hxy⟩ := exists_mem_grading_resolutionφ₀ M n y.val y.property
    (by have hv := congrArg Subtype.val h; simpa using hv)
  exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩

/-- Exactness of the augmented complex at `I_{p+1}`, in each degree. -/
theorem resolutionAugmented_exact_succ (p : ℕ) (n : ℤ) (y : (resolutionI M (p + 1)).grading n)
    (h : (resolutionMap M (p + 1)).gradedMap n y = 0) :
    ∃ z : (resolutionI M p).grading n, (resolutionMap M p).gradedMap n z = y := by
  obtain ⟨z, hz, hzy⟩ := exists_mem_grading_resolutionMap M p n y.val y.property
    (by have hv := congrArg Subtype.val h; simpa using hv)
  exact ⟨⟨z, hz⟩, Subtype.ext hzy⟩

/-- The complex of complexes `0 → M^• → I₀^• → I₁^• → ⋯` is exact. -/
theorem acyclic_augment_resolution : (resolutionAugmented M).Acyclic := by
  intro j
  rcases j with _ | p
  · rw [HomologicalComplex.exactAt_iff' (resolutionAugmented M) 0 0 1
      CochainComplex.prev_nat_zero (ComplexShape.next_eq' _ rfl)]
    apply HomologicalComplex.exact_of_degreewise_exact
    intro n
    rw [CategoryTheory.ShortComplex.moduleCat_exact_iff]
    intro x₂ hx₂
    refine ⟨0, ?_⟩
    rw [resolutionAug₀_gradedMap_eq_zero M n x₂ hx₂]
    exact map_zero _
  · rw [HomologicalComplex.exactAt_iff' (resolutionAugmented M) p (p + 1) (p + 2)
      (CochainComplex.prev_nat_succ p) (ComplexShape.next_eq' _ rfl)]
    apply HomologicalComplex.exact_of_degreewise_exact
    intro n
    rw [CategoryTheory.ShortComplex.moduleCat_exact_iff]
    intro x₂ hx₂
    rcases p with _ | p
    · have hx : (resolutionMap M 0).gradedMap n x₂ = 0 :=
        (resolutionDouble_d_f_apply M 0 n x₂).symm.trans hx₂
      obtain ⟨x, hxy⟩ := resolutionAugmented_exact_one M n x₂ hx
      exact ⟨x, hxy⟩
    · have hx : (resolutionMap M (p + 1)).gradedMap n x₂ = 0 :=
        (resolutionDouble_d_f_apply M (p + 1) n x₂).symm.trans hx₂
      obtain ⟨z, hzy⟩ := resolutionAugmented_exact_succ M p n x₂ hx
      exact ⟨z, (resolutionDouble_d_f_apply M p n z).trans hzy⟩

/-- If the class of `y ∈ Iₚ^q` in `Coker(d_{Iₚ})` goes to zero in `Coker(d_{I_{p+1}})`, then it is
the class of the image of an element of `Mₚ^q`. -/
theorem exists_grading_pOpcycles_resolutionφ (p : ℕ) (q : ℤ)
    (y : (resolutionI M p).grading q)
    (h : HomologicalComplex.opcyclesMap
      ((forgetToCochainComplex A).map (resolutionMap M p)) q
      (((forgetToCochainComplex A).obj (resolutionI M p)).pOpcycles q y) = 0) :
    ∃ s : (resolutionModule M p).grading q,
      ((forgetToCochainComplex A).obj (resolutionI M p)).pOpcycles q
          ((resolutionφ M p).gradedMap q s)
        = ((forgetToCochainComplex A).obj (resolutionI M p)).pOpcycles q y := by
  rw [opcyclesMap_pOpcycles] at h
  obtain ⟨w, hw⟩ := exists_eq_d_of_pOpcycles_eq_zero (resolutionI M (p + 1)) q _ h
  obtain ⟨u, hu⟩ := (dualResolutionStep (resolutionModule M (p + 1))).exists_eq_d
    ((Hom.cokernelπ (resolutionφ M p)).toFun (y : (resolutionI M p).M)) ⟨w, hw⟩
  have hmem : (Hom.cokernelπ (resolutionφ M p)).toFun (y : (resolutionI M p).M)
      ∈ (resolutionModule M (p + 1)).grading q :=
    (Hom.cokernelπ (resolutionφ M p)).map_grading q _ y.property
  obtain ⟨u', hu'mem, hu'⟩ := exists_mem_grading_eq_d (resolutionModule M (p + 1)) hmem hu
  obtain ⟨v, hvmem, hv⟩ := (resolutionφ M p).exists_mem_grading_cokernelπ (n := q - 1) hu'mem
  have hdv : (resolutionI M p).d v ∈ (resolutionI M p).grading q := by
    have hd := (resolutionI M p).d_mem (q - 1) v hvmem
    simpa using hd
  have hker : (Hom.cokernelπ (resolutionφ M p)).toFun
      ((y : (resolutionI M p).M) - (resolutionI M p).d v) = 0 := by
    rw [map_sub]
    have hcd : (Hom.cokernelπ (resolutionφ M p)).toFun ((resolutionI M p).d v)
        = (resolutionModule M (p + 1)).d ((Hom.cokernelπ (resolutionφ M p)).toFun v) :=
      LinearMap.congr_fun (Hom.cokernelπ (resolutionφ M p)).map_d v
    rw [hcd, hv, hu', sub_self]
  obtain ⟨s, hsmem, hs⟩ := (resolutionφ M p).exists_mem_grading_of_mem_range
    (show (y : (resolutionI M p).M) - (resolutionI M p).d v ∈ (resolutionI M p).grading q from
      Submodule.sub_mem _ y.property hdv)
    ((Hom.cokernelπ_eq_zero_iff _ _).1 hker)
  refine ⟨⟨s, hsmem⟩, ?_⟩
  have hz : ((forgetToCochainComplex A).obj (resolutionI M p)).pOpcycles q
      ⟨(resolutionI M p).d v, hdv⟩ = 0 :=
    pOpcycles_eq_zero_of_eq_d (resolutionI M p) (q - 1) q (by ring) ⟨_, hdv⟩ v hvmem rfl
  have heq : (resolutionφ M p).gradedMap q ⟨s, hsmem⟩
      = y - ⟨(resolutionI M p).d v, hdv⟩ := Subtype.ext hs
  rw [heq, map_sub, hz, sub_zero]

/-- If the class of the image of `y ∈ M^q` in `Coker(d_{I₀})` vanishes, then the class of `y` in
`Coker(d_M)` vanishes. -/
theorem pOpcycles_eq_zero_of_resolutionAug₀ (q : ℤ) (y : M.grading q)
    (h : HomologicalComplex.opcyclesMap ((forgetToCochainComplex A).map (resolutionAug₀ M)) q
      (((forgetToCochainComplex A).obj M).pOpcycles q y) = 0) :
    ((forgetToCochainComplex A).obj M).pOpcycles q y = 0 := by
  rw [opcyclesMap_pOpcycles] at h
  obtain ⟨w, hw⟩ := exists_eq_d_of_pOpcycles_eq_zero (resolutionI M 0) q _ h
  obtain ⟨v, hv⟩ := (dualResolutionStep (resolutionModule M 0)).exists_eq_d (y : M.M) ⟨w, hw⟩
  obtain ⟨v', hv'mem, hv'⟩ := exists_mem_grading_eq_d M y.property hv
  exact pOpcycles_eq_zero_of_eq_d M (q - 1) q (by ring) y v' hv'mem hv'

/-- The map `Coker(d_M) → Coker(d_{I₀})` is injective. -/
theorem opcycles_resolutionAug₀_eq_zero (q : ℤ)
    (z : ((forgetToCochainComplex A).obj M).opcycles q)
    (h : HomologicalComplex.opcyclesMap
      ((forgetToCochainComplex A).map (resolutionAug₀ M)) q z = 0) : z = 0 := by
  obtain ⟨y, rfl⟩ := pOpcycles_surjective M q z
  exact pOpcycles_eq_zero_of_resolutionAug₀ M q y h

/-- Exactness of the complex of cokernels at `Coker(d_{I₀})`. -/
theorem opcycles_exact_one (q : ℤ)
    (x : ((forgetToCochainComplex A).obj (resolutionI M 0)).opcycles q)
    (h : HomologicalComplex.opcyclesMap
      ((forgetToCochainComplex A).map (resolutionMap M 0)) q x = 0) :
    ∃ z, HomologicalComplex.opcyclesMap
      ((forgetToCochainComplex A).map (resolutionAug₀ M)) q z = x := by
  obtain ⟨y, rfl⟩ := pOpcycles_surjective (resolutionI M 0) q x
  obtain ⟨s, hs⟩ := exists_grading_pOpcycles_resolutionφ M 0 q y h
  exact ⟨((forgetToCochainComplex A).obj M).pOpcycles q s, by
    rw [opcyclesMap_pOpcycles]; exact hs⟩

/-- Exactness of the complex of cokernels at `Coker(d_{I_{p+1}})`. -/
theorem opcycles_exact_succ (p : ℕ) (q : ℤ)
    (x : ((forgetToCochainComplex A).obj (resolutionI M (p + 1))).opcycles q)
    (h : HomologicalComplex.opcyclesMap
      ((forgetToCochainComplex A).map (resolutionMap M (p + 1))) q x = 0) :
    ∃ z, HomologicalComplex.opcyclesMap
      ((forgetToCochainComplex A).map (resolutionMap M p)) q z = x := by
  obtain ⟨y, rfl⟩ := pOpcycles_surjective (resolutionI M (p + 1)) q x
  obtain ⟨s, hs⟩ := exists_grading_pOpcycles_resolutionφ M (p + 1) q y h
  obtain ⟨t, htmem, ht⟩ := (resolutionφ M p).exists_mem_grading_cokernelπ (n := q) s.property
  refine ⟨((forgetToCochainComplex A).obj (resolutionI M p)).pOpcycles q ⟨t, htmem⟩, ?_⟩
  rw [opcyclesMap_pOpcycles]
  refine Eq.trans (congrArg (((forgetToCochainComplex A).obj
    (resolutionI M (p + 1))).pOpcycles q) ?_) hs
  refine Subtype.ext ?_
  rw [Hom.gradedMap_apply, Hom.gradedMap_apply, resolutionMap_toFun_apply, ht]

/-- The `p`-th differential of the complex of cokernels is induced by `fₚ`. -/
theorem opcyclesMap_resolutionDouble_d (p : ℕ) (q : ℤ)
    (x : ((forgetToCochainComplex A).obj (resolutionI M p)).opcycles q) :
    HomologicalComplex.opcyclesMap ((resolutionDouble M).d p (p + 1)) q x
      = HomologicalComplex.opcyclesMap
          ((forgetToCochainComplex A).map (resolutionMap M p)) q x := by
  rw [resolutionDouble_d_eq]

/-- For every `q` the complex `0 → Coker(d_M^q) → Coker(d_{I₀}^q) → Coker(d_{I₁}^q) → ⋯` is exact.
-/
theorem acyclic_opcycles_augment_resolution (q : ℤ) :
    (((HomologicalComplex.opcyclesFunctor (ModuleCat.{u} R) (ComplexShape.up ℤ)
      q).mapHomologicalComplex (ComplexShape.up ℕ)).obj (resolutionAugmented M)).Acyclic := by
  intro j
  rcases j with _ | p
  · rw [HomologicalComplex.exactAt_iff' _ 0 0 1
      CochainComplex.prev_nat_zero (ComplexShape.next_eq' _ rfl),
      CategoryTheory.ShortComplex.moduleCat_exact_iff]
    intro x₂ hx₂
    refine ⟨0, ?_⟩
    rw [opcycles_resolutionAug₀_eq_zero M q x₂ hx₂]
    exact map_zero _
  · rw [HomologicalComplex.exactAt_iff' _ p (p + 1) (p + 2)
      (CochainComplex.prev_nat_succ p) (ComplexShape.next_eq' _ rfl),
      CategoryTheory.ShortComplex.moduleCat_exact_iff]
    intro x₂ hx₂
    rcases p with _ | p
    · have hx : HomologicalComplex.opcyclesMap
          ((forgetToCochainComplex A).map (resolutionMap M 0)) q x₂ = 0 :=
        (opcyclesMap_resolutionDouble_d M 0 q x₂).symm.trans hx₂
      exact opcycles_exact_one M q x₂ hx
    · have hx : HomologicalComplex.opcyclesMap
          ((forgetToCochainComplex A).map (resolutionMap M (p + 1))) q x₂ = 0 :=
        (opcyclesMap_resolutionDouble_d M (p + 1) q x₂).symm.trans hx₂
      obtain ⟨z, hz⟩ := opcycles_exact_succ M p q x₂ hx
      exact ⟨z, (opcyclesMap_resolutionDouble_d M p q z).trans hz⟩

/-- The homomorphism `M ⟶ I` is a quasi-isomorphism. -/
theorem quasiIso_resolutionAug :
    QuasiIso ((forgetToCochainComplex A).map (resolutionAug M)) :=
  HomologicalComplex₂.quasiIso_of_isProductTotal
    (K := resolutionDouble M)
    ((forgetToCochainComplex A).map (resolutionAug₀ M)) (resolutionAug₀_w M)
    ((forgetToCochainComplex A).map (resolutionAug M))
    (acyclic_augment_resolution M) (acyclic_opcycles_augment_resolution M)
    (towerTotalProductTotalIso (resolutionI M) (resolutionMap M) (resolutionMap_resolutionMap M))
    (toProductTotal_towerTotal (resolutionI M) (resolutionMap M) (resolutionMap_resolutionMap M)
      M (resolutionAug M) (resolutionAug₀ M)
      (resolutionTotal.π_resolutionAug_zero M)
      (fun i x ↦ resolutionTotal.π_resolutionAug_succ M i x)
      (resolutionAug₀_w M))

end Resolution

end DifferentialGradedModule

end
