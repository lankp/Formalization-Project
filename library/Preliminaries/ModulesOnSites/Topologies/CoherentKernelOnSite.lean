/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Topologies/CoherentKernelOnSite.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; corrected; reduced to what the
library needs; names of modules. It was changed by Pat Lank in 2026.
-/
module

public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.GradedModuleAbelian
public import Preliminaries.ModulesOnSites.Topologies.ModuleTypesOnSite
import Preliminaries.ModulesOnSites.Sheaf.ULiftUnit

/-!
# Kernels of coherent sheaves of modules on a site

## Main results

* `DCAG.SheafOfModules.isCoherentOnSite_of_injective`: a subsheaf of finite type of a coherent sheaf
  of modules is coherent.
* `DCAG.SheafOfModules.isFiniteType_kerObj_of_isCoherentOnSite`: the kernel of a morphism from a
  sheaf of modules of finite type to a coherent one is of finite type.
* `DCAG.SheafOfModules.isCoherentOnSite_kernel`: the kernel of a morphism of coherent sheaves of
  modules is coherent.

## References

* [Stacks Project, Tag 01BY](https://stacks.math.columbia.edu/tag/01BY)
* [Stacks Project, Tag 03DL](https://stacks.math.columbia.edu/tag/03DL)
* [Stacks Project, Tag 01B7](https://stacks.math.columbia.edu/tag/01B7)
* [Stacks Project, Tag 07UC](https://stacks.math.columbia.edu/tag/07UC)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite PresheafOfModules SheafOfModules

universe u v w m

namespace DCAG.SheafOfModules

/-! ### Elementary identities about sections and linear combinations -/

section Elementary

variable {C : Type u} [Category.{v} C] {R : Cᵒᵖ ⥤ RingCat.{w}}

/-- A morphism of presheaves of modules is linear on sections. -/
lemma hom_app_smul {P Q : PresheafOfModules.{m} R} (φ : P ⟶ Q) (X : Cᵒᵖ) (a : R.obj X)
    (z : P.obj X) : Hom.app φ X (a • z) = a • Hom.app φ X z :=
  (ConcreteCategory.hom (Hom.app φ X)).map_smul a z

/-- The restriction of a linear combination of sections is the linear combination of the
restrictions, with the coefficients restricted along the structure map of the ring. -/
lemma map_sum_smul {P : PresheafOfModules.{m} R} {X Y : Cᵒᵖ} (h : X ⟶ Y) {n : ℕ}
    (b : Fin n → R.obj X) (z : Fin n → P.obj X) :
    P.map h (∑ i, b i • z i) = ∑ i, R.map h (b i) • P.map h (z i) :=
  (map_sum (ConcreteCategory.hom (P.map h)) (fun i => b i • z i) Finset.univ).trans
    (Finset.sum_congr rfl (fun i _ => P.map_smul h (b i) (z i)))

/-- The restriction maps of the presheaf of relations among a finite family of sections act
coefficientwise. -/
lemma relations_map_apply_val {P : PresheafOfModules.{m} R} {U : C} {n : ℕ}
    (s : Fin n → P.obj (op U)) {V W : Over U} (h : W ⟶ V)
    (y : (relations P s).obj (op V)) (i : Fin n) :
    ((relations P s).map h.op y).val i = R.map h.left.op (y.val i) := rfl

/-- The restriction of a linear combination of restrictions of sections. -/
lemma map_sum_smul_map (P : PresheafOfModules.{m} R) {U V W : C} (k : W ⟶ V) {g : V ⟶ U} {h : W ⟶ U}
    (hh : k ≫ g = h) {n : ℕ} (a : Fin n → R.obj (op V)) (z : Fin n → P.obj (op U)) :
    P.map k.op (∑ i, a i • P.map g.op (z i)) = ∑ i, R.map k.op (a i) • P.map h.op (z i) :=
  (map_sum_smul k.op a _).trans (Finset.sum_congr rfl fun i _ ↦ congrArg (R.map k.op (a i) • ·)
    ((map_comp_apply P g.op k.op (z i)).symm.trans
      (P.congr_map_apply (by rw [← op_comp, hh]) (z i))))

/-- A morphism of presheaves of modules maps a linear combination of restrictions to the linear
combination of the restrictions of the images. -/
lemma hom_app_sum_smul_map {P Q : PresheafOfModules.{m} R} (φ : P ⟶ Q) {X Y : Cᵒᵖ}
    (h : X ⟶ Y) {n : ℕ} (a : Fin n → R.obj Y) (z : Fin n → P.obj X) :
    Hom.app φ Y (∑ i, a i • P.map h (z i)) = ∑ i, a i • Q.map h (Hom.app φ X (z i)) := by
  refine (map_sum (ConcreteCategory.hom (Hom.app φ Y)) (fun i => a i • P.map h (z i))
    Finset.univ).trans (Finset.sum_congr rfl fun i _ => ?_)
  exact (hom_app_smul φ Y (a i) _).trans (congrArg (a i • ·) (naturality_apply φ h (z i)))

end Elementary

section Algebra

/-- The underlying element of a linear combination formed inside a submodule. -/
lemma coe_sum_smul {A : Type*} [Ring A] {Mod : Type*} [AddCommGroup Mod] [Module A Mod]
    {q : Submodule A Mod} {p : ℕ} (d : Fin p → A) (y : Fin p → q) :
    ((∑ j, d j • y j : q) : Mod) = ∑ j, d j • (y j : Mod) := by
  simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul]

/-- Coefficientwise form of `DCAG.SheafOfModules.coe_sum_smul` for a submodule of a finite
product of copies of the ring. -/
lemma coe_sum_smul_apply {A : Type*} [Ring A] {n p : ℕ} {q : Submodule A (Fin n → A)}
    (d : Fin p → A) (y : Fin p → q) (i : Fin n) :
    ((∑ j, d j • y j : q) : Fin n → A) i = ∑ j, d j * (y j : Fin n → A) i := by
  simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]

/-- Collecting a linear combination of linear combinations. -/
lemma sum_smul_sum_smul_of_fin {A : Type*} [Ring A] {Mod : Type*} [AddCommGroup Mod]
    [Module A Mod] {p n : ℕ} (c : Fin p → A) (b : Fin p → Fin n → A) (z : Fin n → Mod) :
    ∑ j, c j • (∑ i, b j i • z i) = ∑ i, (∑ j, c j * b j i) • z i := by
  simp only [Finset.smul_sum, Finset.sum_smul, smul_smul]
  exact Finset.sum_comm

end Algebra

/-! ### The sectionwise finite-type condition -/

section SectionwiseFiniteType

variable {C : Type u} [Category.{v} C] {R : Cᵒᵖ ⥤ RingCat.{w}} {J : GrothendieckTopology C}

/-- Generation by finitely many sections transports along an isomorphism of presheaves of
modules. -/
theorem generates_of_iso {P Q : PresheafOfModules.{m} R} (e : P ≅ Q) {U : C} {n : ℕ}
    {x : Fin n → P.obj (op U)} (hx : Generates J P x) :
    Generates J Q (fun i => Hom.app e.hom (op U) (x i)) := by
  intro V f t
  obtain ⟨S, hS, hgen⟩ := hx V f (Hom.app e.inv (op V) t)
  refine ⟨S, hS, fun W g hg => ?_⟩
  obtain ⟨a, ha⟩ := hgen W g hg
  refine ⟨a, ?_⟩
  simp only [restrictₛₗ_apply] at ha ⊢
  refine (hom_app_sum_smul_map e.hom _ a x).symm.trans ?_
  refine (congrArg (fun z => Hom.app e.hom (op W) z) ha).trans ?_
  rw [naturality_apply]
  exact congrArg (fun z => Q.map g.op z)
    (congrArg (fun z : Q ⟶ Q => Hom.app z (op V) t) e.inv_hom_id)

/-- A section is locally a combination of a finite family if its restrictions along a covering are.
-/
theorem exists_cover_comb_of_bind
    {M : PresheafOfModules.{m} R} {U V : C} {n : ℕ}
    (s : Fin n → M.obj (op U)) (f : V ⟶ U) (t : M.obj (op V))
    {S₀ : Sieve V} (hS₀ : S₀ ∈ J V)
    (h : ∀ (W : C) (g : W ⟶ V), S₀ g → ∃ T : Sieve W, T ∈ J W ∧
      ∀ (Z : C) (k : Z ⟶ W), T k → ∃ a : Fin n → R.obj (op Z),
        ∑ i, a i • M.restrictₛₗ ((k ≫ g) ≫ f).op (s i) = M.restrictₛₗ (k ≫ g).op t) :
    ∃ T : Sieve V, T ∈ J V ∧ ∀ (W : C) (g : W ⟶ V), T g → ∃ a : Fin n → R.obj (op W),
      ∑ i, a i • M.restrictₛₗ (g ≫ f).op (s i) = M.restrictₛₗ g.op t := by
  classical
  choose T hT hTgen using h
  refine ⟨Sieve.bind S₀.arrows (fun Y g hg => T Y g hg),
    J.bind_covering hS₀ (fun _ _ hg => hT _ _ hg), ?_⟩
  rintro W g ⟨Y, g₁, g₂, hg₂, hg₁, rfl⟩
  exact hTgen Y g₂ hg₂ W g₁ hg₁

/-- A finite family of sections generates if every section is locally a combination of sections that
are locally combinations of the family. -/
theorem generates_of_bind {P : PresheafOfModules.{m} R} {Y : C} {n : ℕ}
    (x : Fin n → P.obj (op Y))
    (h : ∀ (V : C) (f : V ⟶ Y) (t : P.obj (op V)), ∃ S : Sieve V, S ∈ J V ∧
      ∀ (W : C) (g : W ⟶ V), S g → ∃ T : Sieve W, T ∈ J W ∧
        ∀ (Z : C) (k : Z ⟶ W), T k → ∃ a : Fin n → R.obj (op Z),
          ∑ i, a i • P.restrictₛₗ ((k ≫ g) ≫ f).op (x i) = P.restrictₛₗ (k ≫ g).op t) :
    Generates J P x := by
  intro V f t
  obtain ⟨S, hS, hST⟩ := h V f t
  exact exists_cover_comb_of_bind x f t hS hST

/-- A presheaf of modules is of finite type if it is generated by finitely many sections over each
member of a family of objects that covers the site. -/
theorem isFiniteType_presheaf_of_coversTop {M : PresheafOfModules.{m} R}
    {I : Type*} (U : I → C) (hU : J.CoversTop U)
    (hgen : ∀ i, ∃ (n : ℕ) (s : Fin n → M.obj (op (U i))), PresheafOfModules.Generates J M s) :
    PresheafOfModules.IsFiniteType J M := by
  refine ⟨⟨Set.range U, fun t => t.1, fun Z ↦ J.superset_covering (fun Y f hf ↦ ?_) (hU Z), ?_⟩⟩
  · rw [Sieve.mem_ofObjects_iff] at hf ⊢
    obtain ⟨i, ⟨g⟩⟩ := hf
    exact ⟨⟨U i, ⟨i, rfl⟩⟩, ⟨g⟩⟩
  · rintro ⟨x, i, rfl⟩
    exact hgen i

/-- The sectionwise finite-type condition transports along an isomorphism of presheaves of
modules. -/
theorem presheaf_isFiniteType_of_iso {P Q : PresheafOfModules.{m} R} (e : P ≅ Q)
    (h : PresheafOfModules.IsFiniteType J P) : PresheafOfModules.IsFiniteType J Q := by
  obtain ⟨I, U, hU, hgen⟩ := h.exists_generators
  refine ⟨I, U, hU, fun i => ?_⟩
  obtain ⟨n, s, hs⟩ := hgen i
  exact ⟨n, _, generates_of_iso e hs⟩

end SectionwiseFiniteType

/-! ### Sections of the kernel coming from relations -/

section Kernel

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{w}}

/-- The categorical kernel of a morphism of sheaves of modules is its sectionwise kernel. -/
noncomputable def kernelIsoKerObj {M N : SheafOfModules.{m} R} (φ : M ⟶ N) :
    kernel φ ≅ _root_.SheafOfModules.kerObj φ :=
  IsLimit.conePointUniqueUpToIso (kernelIsKernel φ) (_root_.SheafOfModules.kerIsLimit φ)

variable {M N : SheafOfModules.{m} R} (φ : M ⟶ N) {A : C} {n : ℕ}
  (s : Fin n → M.val.obj (op A))

/-- The images under `φ` of a finite family of sections of `M` over `A`. -/
noncomputable abbrev imageSections : Fin n → N.val.obj (op A) :=
  fun i => Hom.app φ.val (op A) (s i)

/-- The section of the kernel of `φ` over `Z.left` of a relation between the images of the sections
`s` over `Z`. -/
noncomputable def kerSectionOfRelation (Z : Over A)
    (ρ : (relations N.val (imageSections φ s)).obj (op Z)) :
    (_root_.SheafOfModules.kerObj φ).val.obj (op Z.left) :=
  ⟨∑ i, ρ.val i • M.val.map Z.hom.op (s i), by
    change Hom.app φ.val (op Z.left) (∑ i, ρ.val i • M.val.map Z.hom.op (s i)) = 0
    refine Eq.trans (map_sum (ConcreteCategory.hom (Hom.app φ.val (op Z.left)))
      (fun i => ρ.val i • M.val.map Z.hom.op (s i)) Finset.univ) ?_
    refine Eq.trans (Finset.sum_congr rfl (fun i (_ : i ∈ Finset.univ) =>
      show Hom.app φ.val (op Z.left) (ρ.val i • M.val.map Z.hom.op (s i))
          = ρ.val i • N.val.map Z.hom.op (Hom.app φ.val (op A) (s i)) from
        (hom_app_smul φ.val (op Z.left) (ρ.val i) _).trans
          (congrArg (fun z => ρ.val i • z) (naturality_apply φ.val Z.hom.op (s i))))) ?_
    have hp := ρ.property
    rw [LinearMap.mem_ker, Fintype.linearCombination_apply] at hp
    exact hp⟩

omit φ in
/-- The coefficients of a linear combination of restrictions of relations. -/
theorem sum_mul_map_relations {P : PresheafOfModules.{m} R.obj} {n p : ℕ} (s : Fin n → P.obj (op A))
    {V W : Over A} (θ : W ⟶ V) (r : Fin p → (relations P s).obj (op V))
    (c : Fin p → R.obj.obj (op W.left)) {x : (relations P s).obj (op W)}
    (h : ∑ j, c j • (relations P s).restrictₛₗ θ.op (r j) = x) (i : Fin n) :
    ∑ j, c j * R.obj.map θ.left.op ((r j).val i) = x.val i :=
  (coe_sum_smul_apply c (fun j ↦ (relations P s).restrictₛₗ θ.op (r j)) i).symm.trans
    (congrFun (congrArg Subtype.val h) i)

/-- The restriction of the section of the kernel of `φ` of a relation. -/
private theorem coe_restrict_kerSectionOfRelation {Z : Over A}
    (ρ : (relations N.val (imageSections φ s)).obj (op Z)) {Y : C} (h : Y ⟶ Z.left) {h' : Y ⟶ A}
    (hh : h ≫ Z.hom = h') :
    Subtype.val ((_root_.SheafOfModules.kerObj φ).val.restrictₛₗ h.op
        (kerSectionOfRelation φ s Z ρ)) =
      ∑ i, R.obj.map h.op (ρ.val i) • M.val.map h'.op (s i) :=
  map_sum_smul_map M.val h hh (fun i ↦ ρ.val i) s

/-- If a linear combination of restrictions of the sections `s` lies in the kernel of `φ`, then its
coefficients are a relation between the images of the sections. -/
private theorem mem_ker_of_sum_smul_eq {V W : C}
    (τ : (_root_.SheafOfModules.kerObj φ).val.obj (op V))
    (g : W ⟶ V) (h : W ⟶ A) (a : Fin n → R.obj.obj (op W))
    (ha : ∑ i, a i • M.val.map h.op (s i) = M.val.map g.op τ.val) :
    a ∈ LinearMap.ker (Fintype.linearCombination (R.obj.obj (op W))
      (fun i ↦ N.val.restrictₛₗ h.op (imageSections φ s i))) := by
  have hτ : Hom.app φ.val (op V) τ.val = 0 := τ.2
  rw [LinearMap.mem_ker, Fintype.linearCombination_apply]
  refine (hom_app_sum_smul_map φ.val h.op a s).symm.trans
    ((congrArg (Hom.app φ.val (op W)) ha).trans ((naturality_apply φ.val g.op τ.val).trans ?_))
  rw [hτ]
  exact map_zero _

/-- If the sections `s` generate `M` over `A` and the relations `r j` generate the relations between
their images over `Z`, then the sections of the `r j` generate the kernel of `φ` over `Z.left`. -/
theorem generates_kerSectionOfRelation (hs : Generates J M.val s)
    {Z : Over A} {p : ℕ}
    (r : Fin p → (relations N.val (imageSections φ s)).obj (op Z))
    (hr : Generates (J.over A) (relations N.val (imageSections φ s)) r) :
    Generates J (_root_.SheafOfModules.kerObj φ).val
      (fun j => kerSectionOfRelation φ s Z (r j)) := by
  refine generates_of_bind _ (fun V f τ => ?_)
  obtain ⟨S, hS, hA⟩ := hs V (f ≫ Z.hom) τ.val
  refine ⟨S, hS, fun W g hg => ?_⟩
  obtain ⟨a, ha⟩ := hA W g hg
  let W' : Over A := Over.mk (g ≫ f ≫ Z.hom)
  let ρ : (relations N.val (imageSections φ s)).obj (op W') :=
    ⟨a, mem_ker_of_sum_smul_eq φ s τ g _ a ha⟩
  let θ : W' ⟶ Z := Over.homMk (g ≫ f) (Category.assoc g f Z.hom)
  obtain ⟨S₂, hS₂, hB⟩ := hr W' θ ρ
  refine ⟨Sieve.overEquiv W' S₂, (J.mem_over_iff S₂).1 hS₂, fun Z' k hk => ?_⟩
  let κ : Over.mk (k ≫ W'.hom) ⟶ W' := Over.homMk k rfl
  obtain ⟨c, hc⟩ := hB (Over.mk (k ≫ W'.hom)) κ ((Sieve.overEquiv_iff S₂ k).1 hk)
  let c' : Fin p → R.obj.obj (op Z') := c
  have key (i : Fin n) : ∑ j, c' j * R.obj.map ((k ≫ g) ≫ f).op ((r j).val i) =
      R.obj.map k.op (a i) := by
    rw [Category.assoc]
    exact sum_mul_map_relations (imageSections φ s) (κ ≫ θ) r c hc i
  refine ⟨c', Subtype.ext ?_⟩
  refine ((coe_sum_smul c' _).trans (Finset.sum_congr rfl fun j _ ↦ congrArg (c' j • ·)
    (coe_restrict_kerSectionOfRelation φ s (r j) ((k ≫ g) ≫ f) (h' := k ≫ g ≫ f ≫ Z.hom)
      (by simp only [Category.assoc])))).trans ?_
  refine ((sum_smul_sum_smul_of_fin c' _ _).trans
    (Finset.sum_congr rfl fun i _ ↦ congrArg (· • _) (key i))).trans ?_
  exact (map_sum_smul_map M.val k rfl a s).symm.trans ((congrArg (M.val.map k.op) ha).trans
    (map_comp_apply M.val g.op k.op τ.val).symm)

end Kernel

/-! ### Subobjects of a coherent sheaf of modules -/

section Subobject

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{w}}

/-- The relations between sections of a subsheaf are the relations between their images. -/
noncomputable def relationsIsoOfInjective {K M : SheafOfModules.{m} R} (ι : K ⟶ M)
    (hι : ∀ X, Function.Injective (Hom.app ι.val X))
    {U : C} {n : ℕ} (x : Fin n → K.val.obj (op U)) :
    relations K.val x ≅ relations M.val (fun i => Hom.app ι.val (op U) (x i)) := by
  refine PresheafOfModules.isoMk (fun V => (LinearEquiv.ofEq _ _ ?_).toModuleIso) ?_
  · refine Submodule.ext (fun c => ?_)
    rw [LinearMap.mem_ker, LinearMap.mem_ker, Fintype.linearCombination_apply,
      Fintype.linearCombination_apply]
    have hmap : ∑ i, c i • M.val.restrictₛₗ V.unop.hom.op (Hom.app ι.val (op U) (x i))
        = Hom.app ι.val (op V.unop.left) (∑ i, c i • K.val.restrictₛₗ V.unop.hom.op (x i)) :=
      ((map_sum (ConcreteCategory.hom (Hom.app ι.val (op V.unop.left)))
        (fun i => c i • K.val.map V.unop.hom.op (x i)) Finset.univ).trans
        (Finset.sum_congr rfl (fun i (_ : i ∈ Finset.univ) =>
          (hom_app_smul ι.val (op V.unop.left) (c i) _).trans
            (congrArg (fun z => c i • z)
              (naturality_apply ι.val V.unop.hom.op (x i)))))).symm
    rw [hmap]
    exact ⟨fun h => by rw [h]; exact map_zero _,
      fun h => hι _ (h.trans (map_zero _).symm)⟩
  · intro V V' h
    ext c
    exact Subtype.ext rfl

/-- A subsheaf of finite type of a coherent sheaf of modules is coherent. -/
theorem isCoherentOnSite_of_injective {K M : SheafOfModules.{m} R} (ι : K ⟶ M)
    (hι : ∀ X, Function.Injective (Hom.app ι.val X))
    (hK : PresheafOfModules.IsFiniteType J K.val) (hM : IsCoherentOnSite M) :
    IsCoherentOnSite K :=
  .mk' hK fun U n x ↦
    presheaf_isFiniteType_of_iso (relationsIsoOfInjective ι hι x).symm
      (hM.kernel_isFiniteType U n (fun i => Hom.app ι.val (op U) (x i)))

/-- A subsheaf of finite type of a coherent sheaf of modules on a site is coherent. -/
theorem isCoherentOnSite_of_mono {M N : SheafOfModules.{m} R} (ι : M ⟶ N) [Mono ι]
    (hN : IsCoherentOnSite N) (hM : PresheafOfModules.IsFiniteType J M.val) :
    IsCoherentOnSite M :=
  isCoherentOnSite_of_injective ι (DCAG.SheafOfModules.injective_app_of_mono ι) hM hN

/-- Coherence on a site is invariant under isomorphism. -/
theorem isCoherentOnSite_of_iso {M N : SheafOfModules.{m} R} (e : M ≅ N)
    (hM : IsCoherentOnSite M) : IsCoherentOnSite N :=
  isCoherentOnSite_of_injective e.inv (DCAG.SheafOfModules.injective_app_of_mono e.inv)
    (presheaf_isFiniteType_of_iso ((_root_.SheafOfModules.forget R).mapIso e) hM.isFiniteType) hM

end Subobject

/-! ### Kernels -/

section Main

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{w}}

/-- The kernel of a morphism from a sheaf of modules of finite type to a coherent sheaf of modules
is of finite type. -/
theorem isFiniteType_kerObj_of_isCoherentOnSite {M N : SheafOfModules.{m} R}
    (hM : PresheafOfModules.IsFiniteType J M.val) (hN : IsCoherentOnSite N) (φ : M ⟶ N) :
    PresheafOfModules.IsFiniteType J (_root_.SheafOfModules.kerObj φ).val := by
  obtain ⟨I, A, hA, hgen⟩ := hM.exists_generators
  choose n s hs using hgen
  choose I' Zc hZc hgen' using fun i =>
    (hN.kernel_isFiniteType (A i) (n i) (imageSections φ (s i))).exists_generators
  choose q r hr using hgen'
  exact isFiniteType_presheaf_of_coversTop
    (I := (i : I) × I' i) (fun ij => (Zc ij.1 ij.2).left) (hA.over hZc) (fun ij =>
      ⟨q ij.1 ij.2, _, generates_kerSectionOfRelation φ (s ij.1) (hs ij.1)
        (r ij.1 ij.2) (hr ij.1 ij.2)⟩)

/-- The kernel of a morphism of coherent sheaves of modules, formed on sections, is coherent. -/
@[ega "0 5.3.4" "more general"]
theorem isCoherentOnSite_kerObj {M N : SheafOfModules.{m} R} (hM : IsCoherentOnSite M)
    (hN : IsCoherentOnSite N) (φ : M ⟶ N) :
    IsCoherentOnSite (_root_.SheafOfModules.kerObj φ) :=
  isCoherentOnSite_of_injective (_root_.SheafOfModules.kerIota φ)
    (DCAG.SheafOfModules.injective_app_of_mono (_root_.SheafOfModules.kerIota φ))
    (isFiniteType_kerObj_of_isCoherentOnSite hM.isFiniteType hN φ) hM

/-- The kernel of a morphism of coherent sheaves of modules is coherent. -/
theorem isCoherentOnSite_kernel {M N : SheafOfModules.{m} R} (hM : IsCoherentOnSite M)
    (hN : IsCoherentOnSite N) (φ : M ⟶ N) : IsCoherentOnSite (kernel φ) :=
  isCoherentOnSite_of_iso (kernelIsoKerObj φ).symm (isCoherentOnSite_kerObj hM hN φ)

end Main

end DCAG.SheafOfModules

end
