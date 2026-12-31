/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleAffineMemberBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.Descent.BigSiteColimits.AffineEssentialSurjectivity
public import SchemeTheory.Descent.BigSiteColimits.AffineGeneratedRelations
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleAffinePresentationSurjectivity
public import SchemeTheory.Descent.BigSiteColimits.AffineMemberBaseChange

/-!
# Base change of the sections over an affine chart

## Main results

* `AlgebraicGeometry.Space.SmallEtale.bijective_liftBaseChange_of_hasGlobalPresentation`: for a
  module with a global presentation, the sections over a smaller affine chart are the base change of
  those over an affine chart.
* `AlgebraicGeometry.Space.SmallEtale.bijective_liftBaseChange_of_hasGlobalPresentation_chart`: the
  statement of `bijective_liftBaseChange_of_hasGlobalPresentation` for charts of the small étale
  site.
* `AlgebraicGeometry.Space.SmallEtale.bijective_liftBaseChange_of_hasGlobalPresentation_overChart`:
  the statement of `bijective_liftBaseChange_of_hasGlobalPresentation` for a module on the small
  étale site and charts over `V`.

## References

* [Stacks Project, Tag 023M](https://stacks.math.columbia.edu/tag/023M)
* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TensorProduct

universe z m t u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)

namespace SmallEtale

/-! ### Exactness of the sections of a presentation over an object with affine underlying scheme -/

section Exactness

variable (hF : IsAlgebraicSpace B S hS F) {V : (smallEtaleRingedSite B S hS F hF).C}
  [HasSheafify ((smallEtaleRingedSite B S hS F hF).J.over V) AddCommGrpCat.{max t u}]
  [((smallEtaleRingedSite B S hS F hF).J.over V).WEqualsLocallyBijective AddCommGrpCat.{max t u}]
  {K I : Type z}
  {Q P N : SheafOfModules.{max t u}
    (((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O)).over V)}
  (κ : ∀ _ : K, SheafOfModules.uliftForPresentation.{u + 1, u, u, u, t}
    (SheafOfModules.unit
      (((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O)).over V)) ⟶ Q)
  (ι : ∀ _ : I, SheafOfModules.uliftForPresentation.{u + 1, u, u, u, t}
    (SheafOfModules.unit
      (((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O)).over V)) ⟶ P)
  (hQ : IsColimit (Cofan.mk Q κ)) (hP : IsColimit (Cofan.mk P ι))
  (a : Q ⟶ P) (b : P ⟶ N)

include κ ι hQ hP in
/-- The sections over an affine chart of a presentation of a sheaf of modules are exact. -/
theorem mem_range_val_app_of_isColimit_cokernelCofork_of_isAffineOver (hab : a ≫ b = 0)
    (hab' : a.val ≫ b.val = 0) (hN : IsColimit (CokernelCofork.ofπ b hab)) (W : Over V)
    (hW : IsAffine ((BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS F).obj W.left)))
    {n₀ : P.val.obj (op W)} (hn₀ : b.val.app (op W) n₀ = 0) :
    n₀ ∈ LinearMap.range (a.val.app (op W)).hom := by
  have hinj := CategoryTheory.Presheaf.injective_app_of_isSeparatedFor
    (Functor.whiskerRight ((PresheafOfModules.toPresheaf
        (((DCAG.SheafOfModules.Tensor.ringSheaf
            (smallEtaleRingedSite B S hS F hF).O)).over V).obj).map
      (cokernel.desc a.val b.val hab')) (CategoryTheory.forget AddCommGrpCat.{max t u}))
    ((smallEtaleRingedSite B S hS F hF).J.over V) W
    (fun s s' hss' ↦ SheafOfModules.exists_mem_forall_map_eq_of_cokernelDesc_app_eq a b hab hN
      hab' W s s' hss')
    (fun T hT ↦ isSeparatedFor_affine_of_injective_map B S hS F hF _
      (injective_map_cokernel_of_isAffineOver B S hS F hF κ ι hQ hP a) W hW T hT)
  exact (PresheafOfModules.isPresheafCokernel_cokernelπ a.val).mem_range_of_app_eq_zero (op W)
    (hinj ((SheafOfModules.cokernelDesc_app_π_app a b hab' (op W) n₀).trans
      (hn₀.trans (map_zero ((cokernel.desc a.val b.val hab').app (op W)).hom).symm)))

end Exactness

/-! ### The sections over an object with affine underlying scheme as a base change -/

section BaseChange

variable (hF : IsAlgebraicSpace B S hS F) {V : (smallEtaleRingedSite B S hS F hF).C}

/-- The action of `A` through a ring isomorphism `R ≃+* A`. -/
private theorem smul_eq_symm_smul {R A X : Type*} [Semiring R] [Semiring A] [AddCommMonoid X]
    [Module R X] [Module A X] (f : R ≃+* A) (hf : ∀ (c : R) (n : X), f c • n = c • n)
    (c : A) (n : X) : c • n = f.symm c • n := by
  rw [← hf (f.symm c) n, f.apply_symm_apply]

/-- The hypothesis of `smul_eq_symm_smul` for the module structure transported along `f`. -/
private theorem smul_compHom_symm {R A X : Type*} [Semiring R] [Semiring A] [AddCommMonoid X]
    [Module R X] (f : R ≃+* A) (c : R) (n : X) :
    letI : Module A X := Module.compHom X f.symm.toRingHom
    f c • n = c • n :=
  congrArg (· • n) (f.symm_apply_apply c)

/-- The bijectivity of a base change map is invariant under compatible isomorphisms. -/
private theorem bijective_liftBaseChange_of_addEquiv {A Bc : Type*} [CommRing A] [CommRing Bc]
    [Algebra A Bc] {X X' Y Y' : Type*} [AddCommGroup X] [AddCommGroup X'] [AddCommGroup Y]
    [AddCommGroup Y'] [Module A X] [Module A X'] [Module A Y] [Module Bc Y]
    [IsScalarTower A Bc Y] [Module A Y'] [Module Bc Y'] [IsScalarTower A Bc Y']
    (r : X →ₗ[A] Y) (r' : X' →ₗ[A] Y') (δ : X ≃+ X') (ε : Y ≃+ Y')
    (hδ : ∀ (c : A) n, δ (c • n) = c • δ n) (hε : ∀ (c : Bc) n, ε (c • n) = c • ε n)
    (hcomm : ∀ n, ε (r n) = r' (δ n)) (hbij : Function.Bijective (r'.liftBaseChange Bc)) :
    Function.Bijective (r.liftBaseChange Bc) :=
  Module.BaseChange.bijective_liftBaseChange_of_comm r r' { δ with map_smul' := hδ }
    { ε with map_smul' := hε } hcomm hbij

section Scalars

variable {C : Type*} [Category* C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}
  (N : SheafOfModules.{m} R) {A Bc : Type*} [CommRing A] [CommRing Bc] [Algebra A Bc] {T W : Cᵒᵖ}

/-- The sections of a sheaf of modules over `T` as a module over a ring isomorphic to that of
`T`. -/
@[implicit_reducible]
private noncomputable def sectionsModule (fA : (R.obj.obj T : Type u) ≃+* A) :
    Module A (N.val.obj T) :=
  Module.compHom _ fA.symm.toRingHom

/-- The sections over `W` as a module over the ring of a larger object. -/
@[implicit_reducible]
private noncomputable def sectionsModuleVia (fB : (R.obj.obj W : Type u) ≃+* Bc) :
    Module A (N.val.obj W) :=
  letI := sectionsModule N fB
  Module.compHom _ (algebraMap A Bc)

/-- The two module structures on the sections over `W` are compatible. -/
private theorem isScalarTower_sectionsModuleVia (fB : (R.obj.obj W : Type u) ≃+* Bc) :
    letI := sectionsModule N fB
    letI : Module A (N.val.obj W) := sectionsModuleVia N fB
    IsScalarTower A Bc (N.val.obj W) :=
  letI := sectionsModule N fB
  letI : Module A (N.val.obj W) := sectionsModuleVia N fB
  IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl

/-- The restriction of sections, linear over a ring isomorphic to that of the larger object. -/
private noncomputable def sectionsRestrict (h : T ⟶ W) (fA : (R.obj.obj T : Type u) ≃+* A)
    (fB : (R.obj.obj W : Type u) ≃+* Bc)
    (halg : ∀ c : A, algebraMap A Bc c = fB ((R.obj.map h).hom (fA.symm c))) :
    letI := sectionsModule N fA
    letI : Module A (N.val.obj W) := sectionsModuleVia N fB
    N.val.obj T →ₗ[A] N.val.obj W :=
  letI := sectionsModule N fA
  letI : Module A (N.val.obj W) := sectionsModuleVia N fB
  { toFun := fun q ↦ N.val.map h q
    map_add' := map_add (N.val.map h).hom
    map_smul' := fun c q ↦ (N.val.map_smul h (fA.symm c) q).trans
      (congrArg (· • N.val.map h q) (((congrArg fB.symm (halg c)).trans
        (fB.symm_apply_apply _)).symm)) }

/-- A morphism of sheaves of modules on sections, linear over a ring isomorphic to that of `T`. -/
private noncomputable def sectionsMap {N N' : SheafOfModules.{m} R} (a : N ⟶ N')
    (fA : (R.obj.obj T : Type u) ≃+* A) :
    letI := sectionsModule N fA
    letI := sectionsModule N' fA
    N.val.obj T →ₗ[A] N'.val.obj T :=
  letI := sectionsModule N fA
  letI := sectionsModule N' fA
  { toFun := fun q ↦ a.val.app T q
    map_add' := map_add (a.val.app T).hom
    map_smul' := fun c q ↦ (a.val.app T).hom.map_smul (fA.symm c) q }

end Scalars

/-- The restriction of the sections of a cokernel of coproducts of copies of the structure sheaf is
a base change. -/
private theorem bijective_liftBaseChange_sectionsRestrict {K I : Type z}
    {Q P N : SheafOfModules.{max (u + 1) m}
      (((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O)).over V)}
    {κ : ∀ _ : K, SheafOfModules.uliftForPresentation.{u + 1, u, u, u, max (u + 1) m}
      (SheafOfModules.unit
        (((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O)).over V)) ⟶
        Q}
    {ι : ∀ _ : I, SheafOfModules.uliftForPresentation.{u + 1, u, u, u, max (u + 1) m}
      (SheafOfModules.unit
        (((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O)).over V)) ⟶
        P}
    (hQ : IsColimit (Cofan.mk Q κ)) (hP : IsColimit (Cofan.mk P ι)) {a : Q ⟶ P} {b : P ⟶ N}
    {hab : a ≫ b = 0} (hcok : IsColimit (CokernelCofork.ofπ b hab)) {T W : Over V} (h : W ⟶ T)
    (hT : IsAffine ((BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS F).obj T.left)))
    (hW : IsAffine ((BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS F).obj W.left)))
    (A Bc : Type*) [CommRing A] [CommRing Bc] [Algebra A Bc]
    (fA : ((((DCAG.SheafOfModules.Tensor.ringSheaf
      (smallEtaleRingedSite B S hS F hF).O)).over V).obj.obj (op T) : Type u) ≃+* A)
    (fB : ((((DCAG.SheafOfModules.Tensor.ringSheaf
      (smallEtaleRingedSite B S hS F hF).O)).over V).obj.obj (op W) : Type u) ≃+* Bc)
    (halg : ∀ c : A, algebraMap A Bc c =
      fB (((((DCAG.SheafOfModules.Tensor.ringSheaf
        (smallEtaleRingedSite B S hS F hF).O)).over V).obj.map h.op).hom (fA.symm c))) :
    letI := sectionsModule N fA
    letI := sectionsModule N fB
    letI : Module A (N.val.obj (op W)) := sectionsModuleVia N fB
    haveI : IsScalarTower A Bc (N.val.obj (op W)) := isScalarTower_sectionsModuleVia N fB
    Function.Bijective ((sectionsRestrict N h.op fA fB halg).liftBaseChange Bc) := by
  let J := (smallEtaleRingedSite B S hS F hF).J.over V
  let R := (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O).over V
  have := GrothendieckTopology.hasSheafify_addCommGrpCat.{max (u + 1) m, u, u + 1} J
  have := GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat.{max (u + 1) m, u, u + 1} J
  have : Epi b := Cofork.IsColimit.epi hcok
  have hab' : a.val ≫ b.val = 0 := by rw [← SheafOfModules.comp_val, hab]; rfl
  let (M : SheafOfModules.{max (u + 1) m} R) : Module A (M.val.obj (op T)) := sectionsModule M fA
  let (M : SheafOfModules.{max (u + 1) m} R) : Module Bc (M.val.obj (op W)) := sectionsModule M fB
  let (M : SheafOfModules.{max (u + 1) m} R) : Module A (M.val.obj (op W)) := sectionsModuleVia M fB
  have (M : SheafOfModules.{max (u + 1) m} R) := isScalarTower_sectionsModuleVia (A := A) M fB
  have hfA (M : SheafOfModules.{max (u + 1) m} R) := smul_compHom_symm (X := M.val.obj (op T)) fA
  have hfB (M : SheafOfModules.{max (u + 1) m} R) := smul_compHom_symm (X := M.val.obj (op W)) fB
  exact SheafOfModules.bijective_liftBaseChange_of_exact_sections κ ι h A Bc
    (tautBasisOfIsAffineCoeffs B S hS F hF κ hQ T hT fA (hfA Q))
    (tautBasisOfIsAffineCoeffs B S hS F hF κ hQ W hW fB (hfB Q))
    (tautBasisOfIsAffineCoeffs B S hS F hF ι hP T hT fA (hfA P))
    (tautBasisOfIsAffineCoeffs B S hS F hF ι hP W hW fB (hfB P))
    (fun _ ↦ tautBasisOfIsAffineCoeffs_apply ..) (fun _ ↦ tautBasisOfIsAffineCoeffs_apply ..)
    (fun _ ↦ tautBasisOfIsAffineCoeffs_apply ..) (fun _ ↦ tautBasisOfIsAffineCoeffs_apply ..)
    (sectionsRestrict Q h.op fA fB halg) (fun _ ↦ rfl) (sectionsRestrict P h.op fA fB halg)
    (fun _ ↦ rfl) (sectionsRestrict N h.op fA fB halg) (fun _ ↦ rfl) a b (sectionsMap a fA)
    (fun _ ↦ rfl) (sectionsMap b fA) (fun _ ↦ rfl) (sectionsMap a fB) (fun _ ↦ rfl)
    (sectionsMap b fB) (fun _ ↦ rfl) (fun q ↦ congr($(hab').app (op T) q))
    (surjective_val_app_of_isColimit_of_isAffineOver B S hS F hF κ ι hQ hP a b hab' hab hcok T hT)
    (surjective_val_app_of_isColimit_of_isAffineOver B S hS F hF κ ι hQ hP a b hab' hab hcok W hW)
    (fun y hy ↦ mem_range_val_app_of_isColimit_cokernelCofork_of_isAffineOver B S hS F hF
      κ ι hQ hP a b hab hab' hcok W hW hy)

/-- For a module with a global presentation, the sections over a smaller affine chart are the base
change of those over an affine chart. -/
theorem bijective_liftBaseChange_of_hasGlobalPresentation
    (M : SheafOfModules.{m}
      (((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O)).over V))
    (hM : M.HasGlobalPresentation)
    {T W : Over V} (h : W ⟶ T)
    (hT : IsAffine ((BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS F).obj T.left)))
    (hW : IsAffine ((BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS F).obj W.left)))
    (A Bc : Type*) [CommRing A] [CommRing Bc] [Algebra A Bc]
    [Module A (M.val.obj (op T))] [Module A (M.val.obj (op W))] [Module Bc (M.val.obj (op W))]
    [IsScalarTower A Bc (M.val.obj (op W))]
    (fA : ((((DCAG.SheafOfModules.Tensor.ringSheaf
      (smallEtaleRingedSite B S hS F hF).O)).over V).obj.obj
      (op T) : Type u) ≃+* A)
    (hfA : ∀ (c : ((((DCAG.SheafOfModules.Tensor.ringSheaf
        (smallEtaleRingedSite B S hS F hF).O)).over V).obj.obj
        (op T) : Type u))
      (n : M.val.obj (op T)), fA c • n = c • n)
    (fB : ((((DCAG.SheafOfModules.Tensor.ringSheaf
      (smallEtaleRingedSite B S hS F hF).O)).over V).obj.obj
      (op W) : Type u) ≃+* Bc)
    (hfB : ∀ (c : ((((DCAG.SheafOfModules.Tensor.ringSheaf
        (smallEtaleRingedSite B S hS F hF).O)).over V).obj.obj
        (op W) : Type u))
      (n : M.val.obj (op W)), fB c • n = c • n)
    (halg : ∀ c : A, algebraMap A Bc c =
      fB (((((DCAG.SheafOfModules.Tensor.ringSheaf
        (smallEtaleRingedSite B S hS F hF).O)).over V).obj.map h.op).hom
        (fA.symm c)))
    (r : M.val.obj (op T) →ₗ[A] M.val.obj (op W))
    (hr : ∀ n, r n = M.val.restrictₛₗ h.op n) :
    Function.Bijective (r.liftBaseChange Bc) := by
  obtain ⟨I, K, P, Q, ι, κ, ⟨hP⟩, ⟨hQ⟩, a, b, hab, ⟨hcok⟩⟩ := hM
  let NU := SheafOfModules.uliftForPresentation.{u + 1, u, u, m, max (u + 1) u} M
  let := sectionsModule NU fA
  let := sectionsModule NU fB
  let : Module A (NU.val.obj (op W)) := sectionsModuleVia NU fB
  have : IsScalarTower A Bc (NU.val.obj (op W)) := isScalarTower_sectionsModuleVia NU fB
  exact bijective_liftBaseChange_of_addEquiv r (sectionsRestrict NU h.op fA fB halg)
    AddEquiv.ulift.symm AddEquiv.ulift.symm
    (fun c n ↦ congrArg ULift.up (smul_eq_symm_smul fA hfA c n))
    (fun c n ↦ congrArg ULift.up (smul_eq_symm_smul fB hfB c n))
    (fun n ↦ congrArg ULift.up (hr n))
    (bijective_liftBaseChange_sectionsRestrict B S hS F hF hQ hP hcok h hT hW A Bc fA fB halg)

/-- The statement of `bijective_liftBaseChange_of_hasGlobalPresentation` for charts of the small
étale site. -/
theorem bijective_liftBaseChange_of_hasGlobalPresentation_chart
    (M : SheafOfModules.{m} ((DCAG.SheafOfModules.Tensor.ringSheaf
        (smallEtaleRingedSite B S hS F hF).O)))
    {V' : (smallEtaleRingedSite B S hS F hF).C} (hM : (M.over V').HasGlobalPresentation)
    {TL WL : (smallEtaleRingedSite B S hS F hF).C} (cT : TL ⟶ V') (cW : WL ⟶ V') (hl : WL ⟶ TL)
    (hcl : hl ≫ cT = cW)
    (hT : IsAffine ((BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS F).obj TL)))
    (hW : IsAffine ((BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS F).obj WL)))
    (A Bc : Type*) [CommRing A] [CommRing Bc] [Algebra A Bc]
    [Module A (M.val.obj (op TL))] [Module A (M.val.obj (op WL))] [Module Bc (M.val.obj (op WL))]
    [IsScalarTower A Bc (M.val.obj (op WL))]
    (fA : (((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O)).obj.obj
      (op TL) : Type u) ≃+* A)
    (hfA : ∀ (c : (((DCAG.SheafOfModules.Tensor.ringSheaf
        (smallEtaleRingedSite B S hS F hF).O)).obj.obj
        (op TL) : Type u))
      (n : M.val.obj (op TL)), fA c • n = c • n)
    (fB : (((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O)).obj.obj
      (op WL) : Type u) ≃+* Bc)
    (hfB : ∀ (c : (((DCAG.SheafOfModules.Tensor.ringSheaf
        (smallEtaleRingedSite B S hS F hF).O)).obj.obj
        (op WL) : Type u))
      (n : M.val.obj (op WL)), fB c • n = c • n)
    (halg : ∀ c : A, algebraMap A Bc c =
      fB ((((DCAG.SheafOfModules.Tensor.ringSheaf
        (smallEtaleRingedSite B S hS F hF).O)).obj.map hl.op).hom
        (fA.symm c)))
    (r : M.val.obj (op TL) →ₗ[A] M.val.obj (op WL))
    (hr : ∀ n, r n = M.val.restrictₛₗ hl.op n) :
    Function.Bijective (r.liftBaseChange Bc) := by
  let fA' : ((((DCAG.SheafOfModules.Tensor.ringSheaf
      (smallEtaleRingedSite B S hS F hF).O)).over V').obj.obj
        (op (Over.mk cT)) : Type u) ≃+* A := fA
  let fB' : ((((DCAG.SheafOfModules.Tensor.ringSheaf
      (smallEtaleRingedSite B S hS F hF).O)).over V').obj.obj
        (op (Over.mk cW)) : Type u) ≃+* Bc := fB
  let := sectionsModule (M.over V') fA'
  let := sectionsModule (M.over V') fB'
  let : Module A ((M.over V').val.obj (op (Over.mk cW))) := sectionsModuleVia (M.over V') fB'
  have : IsScalarTower A Bc ((M.over V').val.obj (op (Over.mk cW))) :=
    isScalarTower_sectionsModuleVia (M.over V') fB'
  exact bijective_liftBaseChange_of_addEquiv r
    (sectionsRestrict (M.over V') (Over.homMk hl hcl : Over.mk cW ⟶ Over.mk cT).op fA' fB' halg)
    (AddEquiv.refl _) (AddEquiv.refl _) (smul_eq_symm_smul fA hfA) (smul_eq_symm_smul fB hfB) hr
    (bijective_liftBaseChange_of_hasGlobalPresentation B S hS F hF (M.over V') hM
      (Over.homMk hl hcl : Over.mk cW ⟶ Over.mk cT) hT hW A Bc fA'
      (smul_compHom_symm fA') fB'
      (smul_compHom_symm fB') halg _ (fun _ ↦ rfl))

/-- The statement of `bijective_liftBaseChange_of_hasGlobalPresentation` for a module on the small
étale site and charts over `V`. -/
theorem bijective_liftBaseChange_of_hasGlobalPresentation_overChart
    (M : SheafOfModules.{m} ((DCAG.SheafOfModules.Tensor.ringSheaf
        (smallEtaleRingedSite B S hS F hF).O)))
    {V V' : (smallEtaleRingedSite B S hS F hF).C} (hM : (M.over V').HasGlobalPresentation)
    (N : SheafOfModules.{m}
      (((DCAG.SheafOfModules.Tensor.ringSheaf
          (smallEtaleRingedSite B S hS F hF).O)).over V)) (hN : N = M.over V)
    {T W : Over V} (cT : T.left ⟶ V') (cW : W.left ⟶ V') (h : W ⟶ T)
    (hcl : h.left ≫ cT = cW)
    (hT : IsAffine ((BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS F).obj T.left)))
    (hW : IsAffine ((BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS F).obj W.left)))
    (A Bc : Type*) [CommRing A] [CommRing Bc] [Algebra A Bc]
    [Module A (N.val.obj (op T))] [Module A (N.val.obj (op W))]
    [Module Bc (N.val.obj (op W))]
    [IsScalarTower A Bc (N.val.obj (op W))]
    (fA : ((((DCAG.SheafOfModules.Tensor.ringSheaf
      (smallEtaleRingedSite B S hS F hF).O)).over V).obj.obj
      (op T) : Type u) ≃+* A)
    (hfA : ∀ (c : ((((DCAG.SheafOfModules.Tensor.ringSheaf
        (smallEtaleRingedSite B S hS F hF).O)).over V).obj.obj
        (op T) : Type u))
      (n : N.val.obj (op T)), fA c • n = c • n)
    (fB : ((((DCAG.SheafOfModules.Tensor.ringSheaf
      (smallEtaleRingedSite B S hS F hF).O)).over V).obj.obj
      (op W) : Type u) ≃+* Bc)
    (hfB : ∀ (c : ((((DCAG.SheafOfModules.Tensor.ringSheaf
        (smallEtaleRingedSite B S hS F hF).O)).over V).obj.obj
        (op W) : Type u))
      (n : N.val.obj (op W)), fB c • n = c • n)
    (halg : ∀ c : A, algebraMap A Bc c =
      fB (((((DCAG.SheafOfModules.Tensor.ringSheaf
        (smallEtaleRingedSite B S hS F hF).O)).over V).obj.map h.op).hom
        (fA.symm c)))
    (r : N.val.obj (op T) →ₗ[A] N.val.obj (op W))
    (hr : ∀ n, r n = N.val.restrictₛₗ h.op n) :
    Function.Bijective (r.liftBaseChange Bc) := by
  subst hN
  let fA' : (((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O)).obj.obj
      (op T.left) : Type u) ≃+* A := fA
  let fB' : (((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O)).obj.obj
      (op W.left) : Type u) ≃+* Bc := fB
  let := sectionsModule M fA'
  let := sectionsModule M fB'
  let : Module A (M.val.obj (op W.left)) := sectionsModuleVia M fB'
  have : IsScalarTower A Bc (M.val.obj (op W.left)) := isScalarTower_sectionsModuleVia M fB'
  exact bijective_liftBaseChange_of_addEquiv r (sectionsRestrict M h.left.op fA' fB' halg)
    (AddEquiv.refl _) (AddEquiv.refl _) (smul_eq_symm_smul fA hfA) (smul_eq_symm_smul fB hfB) hr
    (bijective_liftBaseChange_of_hasGlobalPresentation_chart B S hS F hF M hM cT cW h.left hcl
      hT hW A Bc fA'
      (smul_compHom_symm fA') fB'
      (smul_compHom_symm fB') halg _ (fun _ ↦ rfl))

end BaseChange

end SmallEtale

end AlgebraicGeometry.Space

end
