/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/CoherenceCriteria/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.CoherentSite
public import Preliminaries.ModulesOnSites.Sheaf.CoherentSite
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.InvertibleRankOne
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleSummandNoSliceSheafify
public import Preliminaries.SheavesOfModules.LocallyFree
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.CohomologyOfSchemes.CoherenceCriteria.Affine
public import SchemeTheory.MorphismsOfSchemes.AffineQcohPushforward.Basic
public import SchemeTheory.PropertiesOfSchemes.Cohomology.Coherent.FiniteTilde

/-!
# Coherent modules on a locally Noetherian scheme

Let `X` be a locally Noetherian scheme.

* `DCAG.AlgebraicGeometry.CoherenceCriteria.coherent_tfae`: for a module on `X`, the following are
  equivalent: it is coherent; it is quasi-coherent and of finite type; it is of finite presentation;
  on every affine open, or on the members of an affine open covering, it is associated with a finite
  module.
* `DCAG.AlgebraicGeometry.CoherenceCriteria.structureSheaf_isCoherent`,
  `DCAG.AlgebraicGeometry.CoherenceCriteria.isCoherent_of_isFiniteLocallyFree`,
  `DCAG.AlgebraicGeometry.CoherenceCriteria.isCoherent_of_isInvertible`: the structure sheaf, finite
  locally free modules and invertible modules are coherent.

## References

* [Stacks Project, Tag 01XZ](https://stacks.math.columbia.edu/tag/01XZ)
-/

@[expose] public section

open CategoryTheory Limits SheafOfModules TopologicalSpace
open AlgebraicGeometry
open DCAG.AlgebraicGeometry.CoherentTFAE

universe v₂ u₂ u

namespace DCAG.AlgebraicGeometry.CoherenceCriteria

/-! ### Kernels of morphisms from finite free modules -/

section RingedSpace

variable {X : Type u} [TopologicalSpace X]
  {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}

/-- Over the open `W`, the kernel of every morphism to `M` from a module with finitely many
generating sections is of finite type. -/
def KernelClause (M : SheafOfModules.{u} R) (W : Opens X) : Prop :=
  ∀ (N : SheafOfModules.{u} (R.over W)) (σ : N.GeneratingSections), Finite σ.I →
    ∀ g : N ⟶ M.over W, (kernel g).IsFiniteType

/-- Let `φ` be a morphism from a finite free module over `U` to `M` and `Z` an open of `U`. If `M`
satisfies `KernelClause` on `Z`, the restriction of the kernel of `φ` to `Z` is of finite type. -/
theorem isFiniteType_kernel_over_of_kernelClause {M : SheafOfModules.{u} R}
    (U : Opens X) {A : Type u} [Finite A]
    (φ : (free A : SheafOfModules.{u} (R.over U)) ⟶ M.over U) (Z : Over U)
    (hcl : KernelClause M Z.left) : ((kernel φ).over Z).IsFiniteType := by
  have key : (kernel (φ.over Z)).IsFiniteType := by
    let e := DCAG.SheafOfModules.Site.overOverEquivalence (R := R) U Z
    let τ : ((free A : SheafOfModules.{u} (R.over U)).over Z).GeneratingSections :=
      (free.generatingSections (R := R.over U) A).map (overFunctor (R.over U) Z) (by rfl)
    let σ := τ.map e.inverse (Iso.refl (unit (R.over Z.left)))
    have hfin : Finite σ.I := inferInstanceAs (Finite A)
    have h2 := hcl _ σ hfin
      (e.inverse.map (φ.over Z) ≫ (DCAG.SheafOfModules.Site.overOverIso M U Z).hom)
    have h3 : (kernel (e.inverse.map (φ.over Z))).IsFiniteType :=
      DCAG.SheafOfModules.isFiniteType_of_iso.{u}
        (M := kernel (e.inverse.map (φ.over Z) ≫
          (DCAG.SheafOfModules.Site.overOverIso M U Z).hom))
        (N := kernel (e.inverse.map (φ.over Z)))
        (kernel.mapIso _ (e.inverse.map (φ.over Z))
          (Iso.refl _) (DCAG.SheafOfModules.Site.overOverIso M U Z).symm (by simp))
    have h4 : (e.inverse.obj (kernel (φ.over Z))).IsFiniteType :=
      DCAG.SheafOfModules.isFiniteType_of_iso.{u}
        (PreservesKernel.iso e.inverse (φ.over Z)).symm
    exact DCAG.SheafOfModules.isFiniteType_of_overOverEquivalence_inverse U Z h4
  exact DCAG.SheafOfModules.isFiniteType_of_iso.{u}
    (DCAG.SheafOfModules.overKernelIso φ Z).symm

end RingedSpace

/-- The affine opens contained in `W` cover the final object of the slice site at `W`. -/
theorem coversTop_affineOpens_over {X : Scheme.{u}} (W : X.Opens) :
    ((Opens.grothendieckTopology ↥X).over W).CoversTop
      (fun V : {V : X.Opens // IsAffineOpen V ∧ V ≤ W} =>
        (Over.mk (homOfLE V.2.2) : Over W)) := by
  intro Y
  rw [GrothendieckTopology.mem_over_iff, Opens.mem_grothendieckTopology]
  intro x hx
  obtain ⟨T, hT, hxT, hTY⟩ := Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens hx
  refine ⟨T, homOfLE hTY, ?_, hxT⟩
  rw [Sieve.overEquiv_iff]
  exact (Sieve.mem_ofObjects_iff _ _).2
    ⟨⟨T, hT, hTY.trans (leOfHom Y.hom)⟩, ⟨Over.homMk (homOfLE le_rfl)⟩⟩

/-- A quasi-coherent module on a locally Noetherian scheme satisfies `KernelClause` on every affine
open. -/
theorem kernelClause_of_isAffineOpen {X : Scheme.{u}} [IsLocallyNoetherian X]
    (F : X.Modules) [F.IsQuasicoherent] {V : X.Opens} (hV : IsAffineOpen V) :
    KernelClause F V := by
  intro N σ hσ g
  have := hσ
  obtain ⟨ρ, hρ⟩ := exists_finite_generatingSections_kernel_of_isAffineOpen F hV (σ.π ≫ g)
  have hbp : HasBinaryProducts (Over V) :=
    CategoryTheory.Over.ConstructProducts.over_binaryProduct_of_pullback
  have hρ' : ρ.IsFiniteType := ⟨hρ⟩
  have h1 : (kernel (σ.π ≫ g)).IsFiniteType :=
    DCAG.SheafOfModules.isFiniteType_of_generatingSections.{u} ρ
  exact DCAG.SheafOfModules.isFiniteType_kernel_of_epi_comp σ.π g h1

/-- On a locally Noetherian scheme, the kernel of a morphism from a finite free module over the
slice site at an open `U` to the restriction of a quasi-coherent module is of finite type. -/
theorem isFiniteType_kernel_free {X : Scheme.{u}} [IsLocallyNoetherian X] (F : X.Modules)
    [F.IsQuasicoherent] (U : X.Opens) {A : Type u} [Finite A]
    (φ : (free A : SheafOfModules.{u} (X.ringCatSheaf.over U)) ⟶ F.over U) :
    (kernel φ).IsFiniteType :=
  DCAG.SheafOfModules.LocalKernel.isFiniteType_of_coversTop (kernel φ)
    (fun V : {V : X.Opens // IsAffineOpen V ∧ V ≤ U} => (Over.mk (homOfLE V.2.2) : Over U))
    (coversTop_affineOpens_over U)
    fun V => isFiniteType_kernel_over_of_kernelClause U φ _ (kernelClause_of_isAffineOpen F V.2.1)

/-- A quasi-coherent module of finite type on a locally Noetherian scheme is coherent. -/
theorem isCoherent_of_isQuasicoherent_of_isFiniteType {X : Scheme.{u}} [IsLocallyNoetherian X]
    (F : X.Modules) [F.IsQuasicoherent] [F.IsFiniteType] :
    F.IsCoherent where
  isFiniteType := inferInstance
  kernel_isFiniteType U _ hA φ := have := hA; isFiniteType_kernel_free F U φ

/-! ### Coherent modules -/

/-- A quasi-coherent module of finite type is coherent. -/
private theorem isCoherent_of_and {X : Scheme.{u}} [IsLocallyNoetherian X] (F : X.Modules)
    (h : F.IsQuasicoherent ∧ F.IsFiniteType) : F.IsCoherent :=
  have := h.1
  have := h.2
  isCoherent_of_isQuasicoherent_of_isFiniteType F

/-- A module of finite presentation on a locally Noetherian scheme is coherent. -/
theorem isCoherent_of_isFinitePresentation {X : Scheme.{u}} [IsLocallyNoetherian X]
    (F : X.Modules) (h : F.IsFinitePresentation) : F.IsCoherent :=
  isCoherent_of_and F (isQuasicoherent_isFiniteType_of_isFinitePresentation F h)

/-- A module on a locally Noetherian scheme that is associated with a finite module on every affine
open is coherent. -/
theorem isCoherent_of_isFiniteTildeOn {X : Scheme.{u}} [IsLocallyNoetherian X] (F : X.Modules)
    (h : ∀ (U : X.Opens) (hU : IsAffineOpen U), IsFiniteTildeOn F U hU) :
    F.IsCoherent :=
  isCoherent_of_and F (isQuasicoherent_isFiniteType_of_cover_isFiniteTildeOn F
    (exists_affineOpenCover_isFiniteTildeOn F h))

/-- A module on a locally Noetherian scheme that is associated with a finite module on every member
of an affine open covering is coherent. -/
theorem isCoherent_of_exists_affineOpenCover_isFiniteTildeOn {X : Scheme.{u}}
    [IsLocallyNoetherian X] (F : X.Modules)
    (h : ∃ (ι : Type u) (U : ι → X.Opens), IsOpenCover U ∧
      ∀ i, ∃ hU : IsAffineOpen (U i), IsFiniteTildeOn F (U i) hU) :
    F.IsCoherent :=
  isCoherent_of_and F (isQuasicoherent_isFiniteType_of_cover_isFiniteTildeOn F h)

/-- **Stacks 01XZ.** For a module on a locally Noetherian scheme, the following are equivalent: it
is coherent; it is quasi-coherent and of finite type; it is of finite presentation; on every affine
open it is associated with a finite module; on the members of some affine open covering it is
associated with a finite module. -/
@[stacks 01XZ "five equivalent conditions", ega "I 1.5.1" "(a) <=> (b)"]
theorem coherent_tfae (X : Scheme.{u}) [IsLocallyNoetherian X] (F : X.Modules) :
    List.TFAE [
      F.IsCoherent,
      F.IsQuasicoherent ∧ F.IsFiniteType,
      F.IsFinitePresentation,
      ∀ (U : X.Opens) (hU : IsAffineOpen U), IsFiniteTildeOn F U hU,
      ∃ (ι : Type u) (U : ι → X.Opens),
        IsOpenCover U ∧ ∀ i, ∃ hU : IsAffineOpen (U i), IsFiniteTildeOn F (U i) hU] := by
  tfae_have 1 → 2 := fun h =>
    have := h
    isQuasicoherent_isFiniteType_of_isCoherent F
  tfae_have 2 → 1 := isCoherent_of_and F
  tfae_have 1 → 3 := fun h =>
    have := h
    isFinitePresentation_of_isCoherent' F
  tfae_have 3 → 2 := fun h => isQuasicoherent_isFiniteType_of_isFinitePresentation F h
  tfae_have 2 → 4 := fun h U hU =>
    have := h.1
    have := h.2
    isFiniteTildeOn_of_isQuasicoherent_of_isFiniteType F U hU
  tfae_have 4 → 5 := fun h => exists_affineOpenCover_isFiniteTildeOn F h
  tfae_have 5 → 2 := fun h => isQuasicoherent_isFiniteType_of_cover_isFiniteTildeOn F h
  tfae_finish

/-! ### The structure sheaf -/

section Unit

variable {C : Type u} [Category.{u, u} C] {J : GrothendieckTopology C}
  {R : Sheaf J RingCat.{u}}
  [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- The unit section, as a generating section of the structure sheaf. -/
noncomputable def unitGeneratingSections : (unit R).GeneratingSections where
  I := PUnit.{u + 1}
  s _ := (unit R).unitHomEquiv (𝟙 _)
  epi := by
    have h : ιFree (R := R) (PUnit.unit : PUnit.{u + 1}) ≫
        (unit R).freeHomEquiv.symm (fun _ : PUnit.{u + 1} => (unit R).unitHomEquiv (𝟙 _)) =
        𝟙 _ := by
      rw [← unitHomEquiv_symm_freeHomEquiv_apply]
      simp
    have : IsSplitEpi ((unit R).freeHomEquiv.symm
        (fun _ : PUnit.{u + 1} => (unit R).unitHomEquiv (𝟙 _))) := ⟨⟨_, h⟩⟩
    infer_instance

instance unitGeneratingSections_isFiniteType :
    (unitGeneratingSections (R := R)).IsFiniteType where
  finite := inferInstanceAs (Finite PUnit.{u + 1})

end Unit

/-- The structure sheaf of a scheme is of finite type. -/
instance isFiniteType_unit (X : Scheme.{u}) :
    (SheafOfModules.unit X.ringCatSheaf).IsFiniteType :=
  DCAG.SheafOfModules.isFiniteType_of_generatingSections.{u} unitGeneratingSections

/-- **Stacks 01XZ.** The structure sheaf of a locally Noetherian scheme is coherent. -/
@[instance, stacks 01XZ "the structure sheaf is coherent"]
theorem structureSheaf_isCoherent (X : Scheme.{u}) [IsLocallyNoetherian X] :
    (SheafOfModules.unit X.ringCatSheaf).IsCoherent :=
  isCoherent_of_isQuasicoherent_of_isFiniteType _

/-! ### Finite locally free modules -/

section LocallyFree

variable {C : Type u} [Category.{u, u} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}
  [∀ Y, HasWeakSheafify (J.over Y) AddCommGrpCat.{u}]
  [∀ Y, (J.over Y).WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- A finite locally free module is of finite type. -/
theorem isFiniteType_of_isFiniteLocallyFree (M : SheafOfModules.{u} R)
    [h : _root_.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree M] : M.IsFiniteType := by
  obtain ⟨q, -, hq⟩ := h.exists_isFiniteLocallyFreeData
  exact ⟨q, hq⟩

/-- A finite locally free module is quasi-coherent. -/
theorem isQuasicoherent_of_isFiniteLocallyFree (M : SheafOfModules.{u} R)
    [_root_.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree M] : M.IsQuasicoherent :=
  have : M.IsLocallyFree := inferInstance
  inferInstance

end LocallyFree

/-- **Stacks 01XZ.** A finite locally free module on a locally Noetherian scheme is coherent. -/
@[instance, stacks 01XZ "finite locally free modules are coherent"]
theorem isCoherent_of_isFiniteLocallyFree (X : Scheme.{u}) [IsLocallyNoetherian X]
    (F : X.Modules) [_root_.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree
      (C := Opens ↥X) (J := Opens.grothendieckTopology ↥X) F] : F.IsCoherent :=
  @isCoherent_of_isQuasicoherent_of_isFiniteType X _ F
    (isQuasicoherent_of_isFiniteLocallyFree F) (isFiniteType_of_isFiniteLocallyFree F)

/-! ### Invertible modules -/

/-- The source of a split monomorphism is the kernel of `1 - e` for the associated idempotent `e`.
-/
noncomputable def isoKernelOneSubSplitIdempotent {D : Type u₂} [Category.{v₂} D] [Preadditive D]
    {M P : D} (s : M ⟶ P) [IsSplitMono s] [HasKernel (𝟙 P - retraction s ≫ s)] :
    M ≅ kernel (𝟙 P - retraction s ≫ s) where
  hom := kernel.lift _ s (by
    rw [Preadditive.comp_sub, Category.comp_id, ← Category.assoc, IsSplitMono.id,
      Category.id_comp, sub_self])
  inv := kernel.ι _ ≫ retraction s
  hom_inv_id := by rw [← Category.assoc, kernel.lift_ι, IsSplitMono.id]
  inv_hom_id := by
    refine (cancel_mono (kernel.ι (𝟙 P - retraction s ≫ s))).1 ?_
    have h : kernel.ι (𝟙 P - retraction s ≫ s) ≫ (𝟙 P - retraction s ≫ s) = 0 :=
      kernel.condition _
    rw [Preadditive.comp_sub, Category.comp_id, sub_eq_zero] at h
    rw [Category.assoc, kernel.lift_ι, Category.id_comp, Category.assoc]
    exact h.symm

/-- A module that is coherent in the sense of `SheafOfModules.IsCoherent` is coherent in the
sense of `SheafOfModules.IsCoherent`. -/
theorem isCoherent_of_isCoherent' {X : Scheme.{u}} {F : X.Modules}
    (h : SheafOfModules.IsCoherent F) : F.IsCoherent := ⟨h.1, h.2⟩

/-- A module that is coherent in the sense of `SheafOfModules.IsCoherent` is coherent in the sense
of `SheafOfModules.IsCoherent`. -/
theorem isCoherent'_of_isCoherent {X : Scheme.{u}} {F : X.Modules}
    (h : F.IsCoherent) : SheafOfModules.IsCoherent F := ⟨h.1, h.2⟩

/-- **Stacks 01XZ.** An invertible module on a locally Noetherian scheme is coherent. -/
@[instance, stacks 01XZ "invertible modules are coherent"]
theorem isCoherent_of_isInvertible (X : Scheme.{u}) [IsLocallyNoetherian X] (F : X.Modules)
    [DCAG.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property F] :
    F.IsCoherent := by
  have hG : SheafOfModules.IsCoherent (SheafOfModules.unit X.ringCatSheaf) :=
    isCoherent'_of_isCoherent (structureSheaf_isCoherent X)
  refine isCoherent_of_isCoherent' ?_
  refine @DCAG.SheafOfModules.isCoherent_of_locallyKernelFiniteCoproduct ↥X _
    X.ringCatSheaf F (SheafOfModules.unit X.ringCatSheaf) hG ?_
  intro x
  obtain ⟨I, V, f, hcov, hsum⟩ :=
    DCAG.SheafOfModules.exists_cover_isDirectSummand_finiteFree
      (O := X.sheaf.obj) X.ringCatSheaf.property F ⊤
  obtain ⟨W, g, hgS, hxW⟩ := (Opens.mem_grothendieckTopology ↥X).mp hcov x (Set.mem_univ x)
  obtain ⟨Z, h, g', hg', -⟩ := hgS
  obtain ⟨i⟩ := hg'
  obtain ⟨n, s, hs⟩ := hsum i
  have hbp : HasFiniteBiproducts (SheafOfModules.{u}
      ((DCAG.SheafOfModules.TensorSheafification.structureSheaf X.sheaf.obj
        X.ringCatSheaf.property).over (V i))) :=
    HasFiniteBiproducts.of_hasFiniteProducts
  have := hs
  let e : (∏ᶜ fun _ : Fin n =>
        unit ((DCAG.SheafOfModules.TensorSheafification.structureSheaf X.sheaf.obj
          X.ringCatSheaf.property).over (V i))) ≅
      (∐ fun _ : Fin n => (SheafOfModules.unit X.ringCatSheaf).over (V i)) :=
    (biproduct.isoProduct _).symm ≪≫ biproduct.isoCoproduct _
  let φ := e.inv ≫ (𝟙 _ - retraction s ≫ s) ≫ e.hom
  refine ⟨V i, (leOfHom h) hxW, n, n, φ, ⟨?_⟩⟩
  refine Iso.trans (isoKernelOneSubSplitIdempotent s) ?_
  exact kernel.mapIso (f := 𝟙 _ - retraction s ≫ s) φ e e (by simp [φ])

end DCAG.AlgebraicGeometry.CoherenceCriteria

namespace AlgebraicGeometry

/-- The sheaf on `Spec R` associated with a finite module over a Noetherian ring `R` is coherent. -/
@[ega "I 1.5.1" "c) ⇒ a), for V = Spec(A)"]
public theorem tilde_isCoherent_of_finite {R : CommRingCat.{u}} [IsNoetherianRing R]
    (M : ModuleCat.{u} R) [Module.Finite R M] : (tilde M).IsCoherent :=
  have : (tilde M).IsFiniteType := (tilde_isFiniteType_iff M).mpr inferInstance
  DCAG.AlgebraicGeometry.CoherenceCriteria.isCoherent_of_isQuasicoherent_of_isFiniteType
    (tilde M)

end AlgebraicGeometry

end
