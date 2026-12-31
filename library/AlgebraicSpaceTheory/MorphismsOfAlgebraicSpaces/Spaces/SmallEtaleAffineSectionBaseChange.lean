/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleAffineSectionBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Monoidal.Cartesian.CommGrp_
public import Preliminaries.ModulesOnSites.Topologies.QuasicoherentLocality
public import Preliminaries.DerivedCategories.DerivedCategory.ExactFunctorBoundedBelow
public import Preliminaries.CohomologyOnSites.Modules.CohomologyOfModules
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleAffineMemberBaseChange
public import Preliminaries.Categories.FiberedCategory.IdentityFunctor
public import Preliminaries.HomologicalAlgebra.Abelian.DeltaFunctor.Effaceable
public import Preliminaries.MoreOnAlgebra.DerivedIndexing.Basic
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleAffineSpannedSections
public import SchemeTheory.Descent.BigSiteColimits.AffineSectionBaseChangeExit

/-!
# Sections of a quasi-coherent module over affine étale charts

Let `V` be an affine étale chart of an algebraic space `F` and `M` a quasi-coherent `𝒪_F`-module.
There is a finite affine étale covering of `V` such that `M(W) = 𝒪(W) ⊗ M(V)` for every affine chart
`W` over a member of the covering. The proof is flat descent along the covering.

## Main results

* `AlgebraicGeometry.Space.SmallEtale.exists_hasSectionBaseChangeOn_of_isQuasicoherentOnSite`: the
  covering.

## References

* [Stacks Project, Tag 023M](https://stacks.math.columbia.edu/tag/023M)
* [Stacks Project, Tag 03DW](https://stacks.math.columbia.edu/tag/03DW)
* [Stacks Project, Tag 03M0](https://stacks.math.columbia.edu/tag/03M0)
* [Stacks Project, Tag 03M1](https://stacks.math.columbia.edu/tag/03M1)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TensorProduct

universe z m u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)

namespace SmallEtale

variable {B S hS F} {hF : IsAlgebraicSpace B S hS F} {V : (smallEtaleRingedSite B S hS F hF).C}

/-- The scheme of an object of the slice over `V`. -/
private abbrev sch (Z : Over V) : Scheme.{u} :=
  (BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS F).obj Z.left)

/-- The ring of functions on the scheme of an object of the slice over `V`. -/
private abbrev Fun (Z : Over V) : CommRingCat.{u} := Γ(sch Z, ⊤)

/-- The map on functions given by a morphism of the slice. -/
private abbrev funMap {W Z : Over V} (f : W ⟶ Z) : Fun Z →+* Fun W :=
  ((BigFppfOver.toScheme B S hS).map ((SmallEtale.toOver B S hS F).map f.left)).appTop.hom

private theorem funMap_funMap {W Z T : Over V} (f : W ⟶ Z) (g : Z ⟶ T) (h : W ⟶ T)
    (hfg : f ≫ g = h) (b : Fun T) : funMap f (funMap g b) = funMap h b :=
  appTopGamma_comp_apply_of_eq B S hS F f.left g.left h.left (congrArg Over.Hom.left hfg) b

/-- The algebra structure given by a morphism of the slice. -/
private abbrev funAlgebra {W Z : Over V} (f : W ⟶ Z) : Algebra (Fun Z) (Fun W) :=
  (funMap f).toAlgebra

variable (N : SheafOfModules.{m}
  ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O).over V))

private instance instModuleFun (Z : Over V) : Module (Fun Z) (N.val.obj (op Z)) :=
  inferInstanceAs (Module
    (((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O).over V).obj.obj
      (op Z)) (N.val.obj (op Z)))

/-- The sections over `W` as a module over the functions on `Z`, along a morphism `W ⟶ Z`. -/
private noncomputable abbrev moduleAlong {W Z : Over V} (f : W ⟶ Z) :
    Module (Fun Z) (N.val.obj (op W)) :=
  Module.compHom _ (funMap f)

private theorem isScalarTower_moduleAlong {W Z : Over V} (f : W ⟶ Z) :
    letI := funAlgebra f
    letI := moduleAlong N f
    IsScalarTower (Fun Z) (Fun W) (N.val.obj (op W)) :=
  letI := funAlgebra f
  letI := moduleAlong N f
  IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl

private theorem isScalarTower_moduleAlong_comp {W Z T : Over V} {f : W ⟶ Z} {g : Z ⟶ T}
    {h : W ⟶ T} (hfg : f ≫ g = h) :
    letI := funAlgebra g
    letI := moduleAlong N f
    letI := moduleAlong N h
    IsScalarTower (Fun T) (Fun Z) (N.val.obj (op W)) :=
  letI := funAlgebra g
  letI := moduleAlong N f
  letI := moduleAlong N h
  IsScalarTower.of_algebraMap_smul fun r n ↦ congrArg (· • n) (funMap_funMap f g h hfg r)

/-- The restriction of sections along a morphism of the slice, linear over the functions on its
target. -/
private noncomputable def restrictAlong {W Z : Over V} (f : W ⟶ Z) :
    letI := moduleAlong N f
    N.val.obj (op Z) →ₗ[Fun Z] N.val.obj (op W) :=
  letI := moduleAlong N f
  { toFun := N.val.map f.op
    map_add' := map_add (N.val.map f.op).hom
    map_smul' := N.val.map_smul f.op }

/-- The map `𝒪(W) ⊗ N(Z) ⟶ N(W)` along a morphism `W ⟶ Z` of the slice is bijective. -/
private def HasBaseChangeAlong {W Z : Over V} (f : W ⟶ Z) : Prop :=
  letI := funAlgebra f
  letI := moduleAlong N f
  letI := isScalarTower_moduleAlong N f
  Function.Bijective ((restrictAlong N f).liftBaseChange (Fun W))

variable {N}

/-- Base change along two morphisms gives base change along the composite. -/
private theorem HasBaseChangeAlong.comp {W Z T : Over V} {f : W ⟶ Z} {g : Z ⟶ T} {h : W ⟶ T}
    (hg : HasBaseChangeAlong N g) (hf : HasBaseChangeAlong N f) (hfg : f ≫ g = h) :
    HasBaseChangeAlong N h := by
  subst hfg
  let := funAlgebra f
  let := funAlgebra g
  let := funAlgebra (f ≫ g)
  let := moduleAlong N f
  let := moduleAlong N g
  let := moduleAlong N (f ≫ g)
  have : IsScalarTower (Fun T) (Fun Z) (Fun W) :=
    IsScalarTower.of_algebraMap_eq fun c ↦ (funMap_funMap f g _ rfl c).symm
  have := isScalarTower_moduleAlong N f
  have := isScalarTower_moduleAlong N g
  have := isScalarTower_moduleAlong N (f ≫ g)
  have := isScalarTower_moduleAlong_comp N (f := f) (g := g) rfl
  exact Module.BaseChange.bijective_liftBaseChange_trans (Fun T) (Fun Z) (Fun W)
    (restrictAlong N g) (restrictAlong N f) (restrictAlong N (f ≫ g))
    (fun n ↦ (N.val.restrictₛₗ_restrictₛₗ_op f g n).symm) hg hf

/-- Let `M` have a global presentation over `V'` and let `W ⟶ T` be a morphism of affine charts over
`V'`. The map `𝒪(W) ⊗ M(T) ⟶ M(W)` is bijective. -/
private theorem hasBaseChangeAlong_of_hasGlobalPresentation
    {M : SheafOfModules.{m}
      (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O)}
    {V' : (smallEtaleRingedSite B S hS F hF).C} (hM : (M.over V').HasGlobalPresentation)
    {T W : Over V} (c : T.left ⟶ V') (f : W ⟶ T) (hT : IsAffine (sch T)) (hW : IsAffine (sch W)) :
    HasBaseChangeAlong (M.over V) f :=
  letI := funAlgebra f
  letI := moduleAlong (M.over V) f
  letI := isScalarTower_moduleAlong (M.over V) f
  bijective_liftBaseChange_of_hasGlobalPresentation_overChart B S hS F hF M hM _ rfl
    c (f.left ≫ c) f rfl hT hW (Fun T) (Fun W)
    (sectionRingEquivGamma B S hS F hF T) (fun _ _ ↦ rfl)
    (sectionRingEquivGamma B S hS F hF W) (fun _ _ ↦ rfl) (fun _ ↦ rfl) _ fun _ ↦ rfl

/-- The double and triple overlaps `P i j` and `P₃ i j k` of a family of affine charts over an
affine chart exist and are affine. -/
private theorem exists_affine_overlaps {T : Over V} {ι : Type*} (Y : ι → Over V) (g : ∀ i, Y i ⟶ T)
    (hT : IsAffine (sch T)) (hY : ∀ i, IsAffine (sch (Y i))) :
    ∃ (P : ι → ι → Over V) (P₃ : ι → ι → ι → Over V)
      (pr₁ : ∀ i j, P i j ⟶ Y i) (pr₂ : ∀ i j, P i j ⟶ Y j) (δ : ∀ i, Y i ⟶ P i i)
      (q : ∀ i j k, P₃ i j k ⟶ Y i) (t₁₂ : ∀ i j k, P₃ i j k ⟶ P i j)
      (t₁₃ : ∀ i j k, P₃ i j k ⟶ P i k) (t₂₃ : ∀ i j k, P₃ i j k ⟶ P j k),
      (∀ i j, IsAffine (sch (P i j))) ∧ (∀ i j k, IsAffine (sch (P₃ i j k))) ∧
      (∀ i j, IsPullback (pr₁ i j) (pr₂ i j) (g i) (g j)) ∧
      (∀ i j k, IsPullback (q i j k) (t₂₃ i j k) (g i) (pr₁ j k ≫ g j)) ∧
      (∀ i, δ i ≫ pr₁ i i = 𝟙 (Y i)) ∧ (∀ i, δ i ≫ pr₂ i i = 𝟙 (Y i)) ∧
      (∀ i j k, t₁₂ i j k ≫ pr₁ i j = q i j k) ∧ (∀ i j k, t₁₃ i j k ≫ pr₁ i k = q i j k) ∧
      (∀ i j k, t₁₂ i j k ≫ pr₂ i j = t₂₃ i j k ≫ pr₁ j k) ∧
      (∀ i j k, t₁₃ i j k ≫ pr₂ i k = t₂₃ i j k ≫ pr₂ j k) :=
  exists_affine_family_overlaps B S hS F Y g hT hY

/-- The functions on a fibre product `Y₁ ×_T Y₂` of affine charts are the tensor product of those on
`Y₁` and `Y₂` over those on `T`. -/
private theorem exists_tensor_fun_equiv {P Y₁ Y₂ T : Over V} {p₁ : P ⟶ Y₁} {p₂ : P ⟶ Y₂}
    {g₁ : Y₁ ⟶ T} {g₂ : Y₂ ⟶ T} (h : IsPullback p₁ p₂ g₁ g₂) (hT : IsAffine (sch T))
    (hY₁ : IsAffine (sch Y₁)) (hY₂ : IsAffine (sch Y₂)) :
    letI := funAlgebra g₁
    letI := funAlgebra g₂
    ∃ ψ : Fun Y₁ ⊗[Fun T] Fun Y₂ ≃+* Fun P,
      (∀ b, ψ (b ⊗ₜ 1) = funMap p₁ b) ∧ ∀ c, ψ (1 ⊗ₜ c) = funMap p₂ c :=
  let := funAlgebra g₁
  let := funAlgebra g₂
  let := funAlgebra (p₁ ≫ g₁)
  let := funAlgebra p₂
  exists_ringEquivTensorGamma_of_isPullback B S hS F (V := V) h hT hY₁ hY₂ rfl rfl rfl rfl

/-- Let `Y i ⟶ T` be a finite covering of an affine chart by affine charts. If there is base change
along every morphism of affine charts over some `Y j`, there is base change along `Y i ⟶ T`. -/
private theorem hasBaseChangeAlong_of_family {T : Over V} (hT : IsAffine (sch T))
    {ι : Type z} [Finite ι] (Y : ι → Over V) (g : ∀ i, Y i ⟶ T) (hY : ∀ i, IsAffine (sch (Y i)))
    (hcov : Sieve.ofArrows Y g ∈ ((smallEtaleRingedSite B S hS F hF).J.over V) T)
    (hfppf : Presieve.ofArrows (fun i ↦ sch (Y i)) (fun i ↦ (BigFppfOver.toScheme B S hS).map
      ((SmallEtale.toOver B S hS F).map (g i).left)) ∈ Scheme.fppfPrecoverage (sch T))
    (hN : ∀ j {Z W : Over V} (_ : Z ⟶ Y j) (f : W ⟶ Z), IsAffine (sch Z) → IsAffine (sch W) →
      HasBaseChangeAlong N f) (i : ι) :
    HasBaseChangeAlong N (g i) := by
  obtain ⟨P, P₃, pr₁, pr₂, δ, q, t₁₂, t₁₃, t₂₃, hP, hP₃, hpb, hpb₃, hδ₁, hδ₂, hq₁₂, hq₁₃, h₂, h₃⟩ :=
    exists_affine_overlaps Y g hT hY
  let algY i := funAlgebra (g i); let modY i := moduleAlong N (g i)
  let algP i j := funAlgebra (pr₁ i j ≫ g i); let modP i j := moduleAlong N (pr₁ i j ≫ g i)
  let algYP i j := funAlgebra (pr₂ i j); let modYP i j := moduleAlong N (pr₂ i j)
  let algPP₃ i j k := funAlgebra (t₂₃ i j k); let modPP₃ i j k := moduleAlong N (t₂₃ i j k)
  let modP₃ i j k := moduleAlong N (q i j k ≫ g i)
  have twY i := isScalarTower_moduleAlong N (g i)
  have twP i j := isScalarTower_moduleAlong N (pr₁ i j ≫ g i)
  have twYP i j := isScalarTower_moduleAlong N (pr₂ i j)
  have twPP₃ i j k := isScalarTower_moduleAlong N (t₂₃ i j k)
  have twTYP i j := isScalarTower_moduleAlong_comp N (hpb i j).w.symm
  have twTPP₃ i j k := isScalarTower_moduleAlong_comp N (hpb₃ i j k).w.symm
  choose ψ hψ₁ hψ₂ using fun i j ↦ exists_tensor_fun_equiv (hpb i j) hT (hY i) (hY j)
  choose ψ₃ hψ₃₁ hψ₃₂ using fun i j k ↦ exists_tensor_fun_equiv (hpb₃ i j k) hT (hY i) (hP j k)
  have : Module.FaithfullyFlat (Fun T) (∀ i, Fun (Y i)) :=
    faithfullyFlat_pi_gamma_of_ofArrows_mem_fppfPrecoverage B S hS F Y g hT hY hfppf fun _ ↦ rfl
  exact SheafOfModules.bijective_liftBaseChange_of_family_cancelBaseChange N g pr₁ pr₂ δ t₁₂ t₁₃ t₂₃
    hδ₁ hδ₂ (fun i j k ↦ (hq₁₂ i j k).trans (hq₁₃ i j k).symm) h₂ h₃ hpb hcov _ _ _ _
    (fun i j ↦ funMap (pr₁ i j)) ψ hψ₁ hψ₂ (fun i j k ↦ funMap (q i j k)) ψ₃ hψ₃₁ hψ₃₂
    (fun i j k ↦ funMap (t₁₂ i j k)) (fun i j k ↦ funMap (t₁₃ i j k)) (fun i ↦ funMap (δ i))
    (fun i b ↦ (funMap_funMap _ _ _ (hδ₁ i) b).trans (appTopGamma_id_apply B S hS F b))
    (fun i j k ↦ funMap_funMap _ _ _ (hq₁₂ i j k)) (fun i j k ↦ funMap_funMap _ _ _ (hq₁₃ i j k))
    (fun i j ↦ N.val.map_smul (pr₁ i j).op) (fun i ↦ N.val.map_smul (δ i).op)
    (fun i j k ↦ N.val.map_smul (t₁₂ i j k).op) (fun i j k ↦ N.val.map_smul (t₁₃ i j k).op)
    (fun i j ↦ restrictAlong N (pr₂ i j)) (fun _ _ _ ↦ rfl)
    (fun i j ↦ hN j (𝟙 _) (pr₂ i j) (hY j) (hP i j)) (fun i j k ↦ restrictAlong N (t₂₃ i j k))
    (fun _ _ _ _ ↦ rfl) (fun i j k ↦ hN k (pr₂ j k) (t₂₃ i j k) (hP j k) (hP₃ i j k))
    (.pi fun i ↦ restrictAlong N (g i)) (fun _ _ ↦ rfl) (restrictAlong N <| g ·) (fun _ _ ↦ rfl) i

variable (B S hS F)

/-- Let `M` be quasi-coherent and `V` an affine étale chart. There is a finite covering of `V` such
that `𝒪(W) ⊗ M(V) ⟶ M(W)` is bijective for every affine chart `W` over a member of the covering. -/
theorem exists_hasSectionBaseChangeOn_of_isQuasicoherentOnSite
    (hF : IsAlgebraicSpace B S hS F)
    (M : SheafOfModules.{m}
      ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O)))
    (hM : M.IsQuasicoherentOnSite)
    (V : (smallEtaleRingedSite B S hS F hF).C)
    (hV : IsAffine ((BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS F).obj V))) :
    ∃ (k : ℕ) (Y : Fin k → Over V) (g : ∀ j, Y j ⟶ Over.mk (𝟙 V)),
      Sieve.ofArrows Y g ∈ ((smallEtaleRingedSite B S hS F hF).J.over V) (Over.mk (𝟙 V)) ∧
        HasSectionBaseChangeOn B S hS F hF
          (SheafOfModules.uliftForPresentation.{u + 1, u, u, m, u + 1} (M.over V))
          fun W ↦ IsAffine ((BigFppfOver.toScheme B S hS).obj
            ((SmallEtale.toOver B S hS F).obj W.left)) ∧ ∃ j, Nonempty (W ⟶ Y j) := by
  obtain ⟨I₀, V₀, f₀, hcov₀, hpres⟩ := hM.locally_hasGlobalPresentation V
  obtain ⟨n, Y, g, hY, hle, hcov, hfppf⟩ :=
    exists_finite_affine_ofArrows_le_over B S hS F hF (Over.mk (𝟙 V)) hV
      ((Sieve.overEquiv (Over.mk (𝟙 V) : Over V)).symm (Sieve.ofArrows V₀ f₀))
      (((smallEtaleRingedSite B S hS F hF).J).overEquiv_symm_mem_over
        (Over.mk (𝟙 V)) (Sieve.ofArrows V₀ f₀) hcov₀)
  choose a c _ using fun i ↦ (Sieve.mem_ofArrows_iff V₀ f₀ (g i).left).1
    ((Sieve.overEquiv_symm_iff (Y := (Over.mk (𝟙 V) : Over V)) _ (g i)).1 (hle i))
  have hN (j) {Z W : Over V} (p : Z ⟶ Y j) (f : W ⟶ Z) hZ hW : HasBaseChangeAlong (M.over V) f :=
    hasBaseChangeAlong_of_hasGlobalPresentation (hpres (a j)) (p.left ≫ c j) f hZ hW
  refine ⟨n, Y, g, hcov, fun W ⟨hW, j, ⟨b⟩⟩ ↦ ?_⟩
  have h : HasBaseChangeAlong (M.over V) (Over.mkIdTerminal.from W) :=
    (hasBaseChangeAlong_of_family hV Y g hY hcov hfppf hN j).comp (hN j (𝟙 _) b (hY j) hW)
      (Over.mkIdTerminal.hom_ext _ _)
  intro _ _ _ _ _
  let A := Γ((BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS F).obj V), ⊤)
  let : Module A ((M.over V).val.obj (op (Over.mk (𝟙 V)))) :=
    instModuleFun (M.over V) (Over.mk (𝟙 V))
  let : Module A ((M.over V).val.obj (op W)) := moduleAlong (M.over V) (Over.mkIdTerminal.from W)
  have : IsScalarTower A (Fun W) ((M.over V).val.obj (op W)) :=
    isScalarTower_moduleAlong (M.over V) (Over.mkIdTerminal.from W)
  exact Module.BaseChange.bijective_liftBaseChange_of_comm (A := A) (Bc := Fun W) _
    (restrictAlong (M.over V) (Over.mkIdTerminal.from W))
    { AddEquiv.ulift with map_smul' := fun _ _ ↦ rfl }
    { AddEquiv.ulift with map_smul' := fun _ _ ↦ rfl } (fun _ ↦ rfl) h

end SmallEtale

end AlgebraicGeometry.Space

end
