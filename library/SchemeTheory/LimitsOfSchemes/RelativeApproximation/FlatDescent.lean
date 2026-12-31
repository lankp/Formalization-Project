/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Limits/RelativeApproximation/FlatDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.Schemes.QuasiCoherent.AffineTilde
public import SchemeTheory.MorphismsOfSchemes.Flat.QuasicoherentCriteria
public import SchemeTheory.ConstructionsOfSchemes.RelativeSpecRepresentability.Basic
public import Preliminaries.SheavesOfModules.Quasicoherent
public import Preliminaries.MoreOnAlgebra.Flat.ClosedSubset.FlatAlongZeroLocus
public import Preliminaries.CommutativeAlgebra.SpreadingOut.FlatModel.Packaged
public import Preliminaries.CommutativeAlgebra.Algebra.DirectLimit.Descent.Finite
public import Preliminaries.SitesAndSheaves.SmallSiteSheafification
public import Preliminaries.ModulesOnSites.Topologies.ModuleTypesOnSite
public import Preliminaries.ModulesOnSites.Differentials
public import Preliminaries.CommutativeAlgebra.Flat.ClosedSubset.DirectedColimit
public import Preliminaries.CommutativeAlgebra.SpreadingOut.FlatModel.DirectedModel
public import SchemeTheory.LimitsOfSchemes.AlgebraicGeometry.ModuleLimits.Basic
public import SchemeTheory.LimitsOfSchemes.DescendingMorphisms.Affine
public import SchemeTheory.MoreOnFlatness.Morphisms.FlatMorphisms.EtaleBase
public import SchemeTheory.MoreOnMorphisms.FlatLocus
import SchemeTheory.Divisors.RelativeAssassinTwo.AffineOpen
import SchemeTheory.MoreOnFlatness.FlatteningStratification.AffineFlatness

/-!
# Descending relative flatness of a finitely presented module

A module of finite presentation on a scheme of finite presentation over a stage of a cofiltered
inverse system of quasi-compact and quasi-separated schemes with affine transition morphisms, which
becomes flat over another such scheme on the limit, is flat over it at some later stage.

## Main results

* `AlgebraicGeometry.eventually_isFlatOver_modulePullback`: the statement above.

## References

* [Stacks Project, Tag 05LY](https://stacks.math.columbia.edu/tag/05LY)
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits
open RingedSpaceModuleAdjunction
open scoped TensorProduct

universe w v u

namespace AlgebraicGeometry

/-! ### Modules on a scheme and on its underlying ringed space -/

/-- A module quasi-coherent on the underlying ringed space is quasi-coherent on the scheme. -/
private lemma isQuasicoherent_scheme {X : Scheme.{u}}
    (F : SheafOfModules.{u} (structureSheafRing X.toRingedSpace))
    [hF : SheafOfModules.IsQuasicoherent (R := structureSheafRing X.toRingedSpace) F] :
    SheafOfModules.IsQuasicoherent (R := X.ringCatSheaf) F := hF

/-- A module of finite presentation on the underlying ringed space is so on the scheme. -/
private lemma isFinitePresentation_scheme {X : Scheme.{u}}
    (F : SheafOfModules.{u} (structureSheafRing X.toRingedSpace))
    [hF : SheafOfModules.IsFinitePresentation.{u, u, u}
      (R := structureSheafRing X.toRingedSpace) F] :
    SheafOfModules.IsFinitePresentation.{u, u, u} (R := X.ringCatSheaf) F := hF

/-- The pullback of a quasi-coherent module flat over the base is flat over the new base (compare
[Stacks, Tag 01U8]). -/
private lemma pullback_isFlatOver {X S S' X' : Scheme.{u}} {f : X ⟶ S} {g : S' ⟶ S}
    {g' : X' ⟶ X} {f' : X' ⟶ S'} (h : IsPullback g' f' f g)
    (F : X.Modules) [hF : F.IsQuasicoherent]
    (hflat : IsFlatOver f.toLRSHom.toShHom F) :
    IsFlatOver f'.toLRSHom.toShHom ((Scheme.Modules.pullback g').obj F) :=
  @modulePullback_isFlatOver _ _ _ _ f g g' f' h F hF hflat

/-- A colimit of a directed diagram of rings, with compatible algebra structures, is a directed
colimit of algebras. -/
private theorem isDirectedColimit_of_ringCocone
    {R : Type u} [CommRing R] {α : Type u} [PartialOrder α]
    [Nonempty α] [IsDirected α (· ≤ ·)] (F : α ⥤ CommRingCat.{u})
    (c : Cocone F) [∀ i, Algebra R (F.obj i)] [Algebra R c.pt]
    (b : ∀ i j (_h : i ≤ j), F.obj i →ₐ[R] F.obj j)
    (g : ∀ i, F.obj i →ₐ[R] c.pt)
    (hb : ∀ i j (h : i ≤ j), (b i j h).toRingHom = (F.map (homOfLE h)).hom)
    (hg : ∀ i, (g i).toRingHom = (c.ι.app i).hom)
    (hc : IsColimit c) :
    IsDirectedColimit (fun i ↦ F.obj i) (fun i j h ↦ b i j h) c.pt g := by
  have hb' i j (h : i ≤ j) x : b i j h x = (F.map (homOfLE h)).hom x :=
    congrArg (fun f : F.obj i →+* F.obj j ↦ f x) (hb i j h)
  have hg' i x : g i x = (c.ι.app i).hom x :=
    congrArg (fun f : F.obj i →+* c.pt ↦ f x) (hg i)
  refine ⟨fun i j k hij hjk x ↦ ?_, fun i x ↦ ?_, fun i j hij x ↦ ?_, fun x ↦ ?_, fun i x hx ↦ ?_⟩
  · rw [hb', hb', hb']
    exact (ConcreteCategory.congr_hom (F.map_comp (homOfLE hij) (homOfLE hjk)) x).symm
  · rw [hb']
    exact ConcreteCategory.congr_hom (F.map_id i) x
  · rw [hg', hg', hb']
    exact ConcreteCategory.congr_hom (c.w (homOfLE hij)) x
  · obtain ⟨i, a, ha⟩ := ring_colimit_surjective F c hc x
    exact ⟨i, a, (hg' i a).trans ha⟩
  · obtain ⟨j, h, hj⟩ := ring_colimit_eventually_zero F c hc i x ((hg' i x).symm.trans hx)
    exact ⟨j, h, (hb' i j h x).trans hj⟩

/-- Base changing a directed system of algebras along a module `M` gives a directed system, for any
family of maps that agree with `rTensor` of the algebra maps. -/
private theorem directedSystem_rTensor
    {α : Type v} [Preorder α] {R : Type u} [CommRing R]
    {B : α → Type u} [∀ i, CommRing (B i)] [∀ i, Algebra R (B i)]
    (f : ∀ i j, i ≤ j → B i →ₐ[R] B j) (M : Type u) [AddCommGroup M] [Module R M]
    (hid : ∀ i x, f i i le_rfl x = x)
    (hcomp : ∀ i j k (hij : i ≤ j) (hjk : j ≤ k) x,
      f j k hjk (f i j hij x) = f i k (hij.trans hjk) x)
    (n : ∀ i j, i ≤ j → B i ⊗[R] M → B j ⊗[R] M)
    (hn : ∀ i j h x, n i j h x = LinearMap.rTensor M (f i j h).toLinearMap x) :
    DirectedSystem (fun i ↦ B i ⊗[R] M) (fun i j h ↦ n i j h) := by
  constructor
  · intro i x
    rw [hn, show (f i i le_rfl).toLinearMap = LinearMap.id from LinearMap.ext (hid i)]
    exact LinearMap.rTensor_id_apply M (B i) x
  · intro k j i hij hjk x
    rw [hn j k hjk, hn i j hij, hn i k _, ← LinearMap.rTensor_comp_apply]
    exact congrArg (fun l ↦ LinearMap.rTensor M l x) (LinearMap.ext (hcomp i j k hij hjk))

/-! ### Colimits of rings and of modules -/

/-- The base change of a directed colimit `S` of algebras `B i` to a module `M` is the direct limit
of the modules `B i ⊗ M`. -/
private theorem exists_linearEquiv_directLimit_rTensor
    {α : Type v} [DecidableEq α] [Preorder α] [Nonempty α] [IsDirected α (· ≤ ·)]
    {R : Type u} [CommRing R]
    {B : α → Type u} [∀ i, CommRing (B i)] [∀ i, Algebra R (B i)]
    {f : ∀ i j, i ≤ j → B i →ₐ[R] B j} {S : Type u} [CommRing S] [Algebra R S]
    {g : ∀ i, B i →ₐ[R] S} (hc : IsDirectedColimit B f S g)
    (M : Type u) [AddCommGroup M] [Module R M] :
    ∃ e : S ⊗[R] M ≃ₗ[R] Module.DirectLimit (fun i ↦ B i ⊗[R] M)
        (fun i j h ↦ (f i j h).toLinearMap.rTensor M),
      ∀ i x, e ((g i).toLinearMap.rTensor M x) = Module.DirectLimit.of R α (fun i ↦ B i ⊗[R] M)
        (fun i j h ↦ (f i j h).toLinearMap.rTensor M) i x := by
  have := hc.directedSystem
  let e := hc.linearEquivDirectLimit
  refine ⟨(LinearEquiv.rTensor M e.symm).trans
    (TensorProduct.directLimitLeft (fun i j h ↦ (f i j h).toLinearMap) M), fun i x ↦ ?_⟩
  induction x using TensorProduct.inductionOn with
  | tmul b m =>
    change TensorProduct.directLimitLeft (fun i j h ↦ (f i j h).toLinearMap) M
      (e.symm (g i b) ⊗ₜ[R] m) = _
    rw [e.symm_apply_eq.mpr (hc.linearEquivDirectLimit_of i b).symm]
    exact TensorProduct.directLimitLeft_tmul_of (fun i j h ↦ (f i j h).toLinearMap) M b m
  | add x y hx hy => simp [map_add, hx, hy]

/-- The base change of a directed colimit of algebras to a module `M` is a directed colimit: its
elements come from a stage, and vanish at a stage if they vanish. -/
private theorem rTensor_of_isDirectedColimit
    {α : Type v} [Preorder α] [Nonempty α] [IsDirected α (· ≤ ·)] {R : Type u} [CommRing R]
    {B : α → Type u} [∀ i, CommRing (B i)] [∀ i, Algebra R (B i)]
    {f : ∀ i j, i ≤ j → B i →ₐ[R] B j} {S : Type u} [CommRing S] [Algebra R S]
    {g : ∀ i, B i →ₐ[R] S} (hc : IsDirectedColimit B f S g)
    (M : Type u) [AddCommGroup M] [Module R M] :
    (∀ i j (h : i ≤ j) x, (g j).toLinearMap.rTensor M ((f i j h).toLinearMap.rTensor M x) =
      (g i).toLinearMap.rTensor M x) ∧
    (∀ y : S ⊗[R] M, ∃ i x, (g i).toLinearMap.rTensor M x = y) ∧
    (∀ i x, (g i).toLinearMap.rTensor M x = 0 →
      ∃ j, ∃ h : i ≤ j, (f i j h).toLinearMap.rTensor M x = 0) := by
  classical
  obtain ⟨e, he⟩ := exists_linearEquiv_directLimit_rTensor hc M
  have : DirectedSystem (fun i ↦ B i ⊗[R] M) (fun i j h ↦ (f i j h).toLinearMap.rTensor M) :=
    directedSystem_rTensor f M hc.map_id (fun _ _ _ hij hjk x ↦ hc.map_comp hij hjk x) _
      fun _ _ _ _ ↦ rfl
  refine ⟨fun i j h x ↦ ?_, fun y ↦ ?_, fun i x hx ↦ ?_⟩
  · rw [← LinearMap.rTensor_comp_apply]
    exact congrArg (fun l ↦ LinearMap.rTensor M l x) (LinearMap.ext (hc.comp h))
  · obtain ⟨i, x, hx⟩ := Module.DirectLimit.exists_of (e y)
    exact ⟨i, x, e.injective (by rw [he, hx])⟩
  · exact Module.DirectLimit.of.zero_exact (by rw [← he, hx, map_zero])

/-! ### Flatness in the tensor module colimit -/

attribute [local instance] Algebra.TensorProduct.rightAlgebra in
/-- Let `R ⟶ S` be a directed colimit of ring maps `A i ⟶ B i` of finite presentation that are base
changes of each other. If the module `S ⊗ M₀`, with `M₀` of finite presentation, is flat over `R`,
then `B j ⊗ M₀` is flat over `A j` for all large `j`. -/
private theorem tensor_module_eventually_flat
    {α : Type v} [PartialOrder α] [Nonempty α] [IsDirected α (· ≤ ·)]
    {R S : Type u} [CommRing R] [CommRing S] [Algebra R S] [Algebra.FinitePresentation R S]
    (A : α → Type u) (B : α → Type u) [∀ i, CommRing (A i)] [∀ i, CommRing (B i)]
    {R₀ : Type u} [CommRing R₀] (M₀ : Type u) [AddCommGroup M₀]
    [Module R₀ M₀] [Module.FinitePresentation R₀ M₀] [Algebra R₀ S] [∀ i, Algebra R₀ (B i)]
    (a : ∀ i j, i ≤ j → A i →+* A j) (b : ∀ i j (_h : i ≤ j), B i →ₐ[R₀] B j)
    [∀ i, Algebra (A i) (B i)] [DirectedSystem A (fun i j h ↦ a i j h)]
    (hab : ∀ i j (h : i ≤ j), (b i j h).toRingHom.comp (algebraMap (A i) (B i)) =
      (algebraMap (A j) (B j)).comp (a i j h))
    (ρ : ∀ i, A i →+* R) (hρ : ∀ i j (h : i ≤ j) x, ρ j (a i j h x) = ρ i x)
    (hρs : ∀ r, ∃ i x, ρ i x = r)
    (hρz : ∀ i x, ρ i x = 0 → ∃ j, ∃ h : i ≤ j, a i j h x = 0)
    (g : ∀ i, B i →ₐ[R₀] S) (hc : IsDirectedColimit B b S g)
    (hρg : ∀ i, (g i).toRingHom.comp (algebraMap (A i) (B i)) = (algebraMap R S).comp (ρ i))
    (hpush : ∀ i j (h : i ≤ j),
      IsPushout (CommRingCat.ofHom (a i j h)) (CommRingCat.ofHom (algebraMap (A i) (B i)))
        (CommRingCat.ofHom (algebraMap (A j) (B j))) (CommRingCat.ofHom (b i j h).toRingHom))
    (hflat : letI : Module R (S ⊗[R₀] M₀) :=
      Module.compHom _ (algebraMap R S); Module.Flat R (S ⊗[R₀] M₀))
    (hfp : ∀ i, Algebra.FinitePresentation (A i) (B i)) :
    ∃ i, ∀ j, i ≤ j →
      letI := Module.compHom (B j ⊗[R₀] M₀) (algebraMap (A j) (B j))
      Module.Flat (A j) (B j ⊗[R₀] M₀) := by
  obtain ⟨hν, hνs, hνz⟩ := rTensor_of_isDirectedColimit hc M₀
  have : DirectedSystem B (fun i j h ↦ (b i j h).toRingHom) :=
    ⟨fun i x ↦ hc.map_id i x, fun i j k hjk hij x ↦ hc.map_comp hjk hij x⟩
  have : DirectedSystem (fun i ↦ B i ⊗[R₀] M₀) (fun i j h ↦ (b i j h).rTensorSemilinear M₀) :=
    directedSystem_rTensor b M₀ hc.map_id (fun _ _ _ hij hjk x ↦ hc.map_comp hij hjk x) _
      fun _ _ _ _ ↦ rfl
  let : Module R (S ⊗[R₀] M₀) := Module.compHom _ (algebraMap R S)
  let : SMul R (S ⊗[R₀] M₀) := (Module.compHom (S ⊗[R₀] M₀) (algebraMap R S)).toSMul
  have : IsScalarTower R S (S ⊗[R₀] M₀) := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  have : Module.Flat R (S ⊗[R₀] M₀) := hflat
  exact Module.Flat.eventually_flat_of_directed (R := R) (S := S) (S ⊗[R₀] M₀) a
    (fun i j h ↦ (b i j h).toRingHom) (fun i j h ↦ (b i j h).rTensorSemilinear M₀) hab ρ
    (fun i ↦ (g i).toRingHom) (fun i ↦ (g i).rTensorSemilinear M₀)
    hρ (fun _ _ h x ↦ hc.comp h x) hν hρg hρs hρz hc.jointly_surjective
    (fun _ x hx ↦ hc.exists_eq_zero x hx) hνs hνz hpush
    (fun i j h ↦ AlgHom.isBaseChange_rTensorSemilinear (b i j h) M₀) hfp
    (fun _ ↦ inferInstance)

/-- `tensor_module_eventually_flat` for ring maps given by a morphism of diagrams. -/
private theorem eventually_flat_tensor_of_cocones
    {α : Type u} [PartialOrder α] [Nonempty α] [IsDirected α (· ≤ ·)]
    (A B : α ⥤ CommRingCat.{u}) (cA : Cocone A) (cB : Cocone B)
    (hcA : IsColimit cA) (hcB : IsColimit cB)
    (p : A ⟶ B) (pLimit : cA.pt ⟶ cB.pt)
    (hp : ∀ i, p.app i ≫ cB.ι.app i = cA.ι.app i ≫ pLimit)
    (R₀ : CommRingCat.{u}) (q : (Functor.const α).obj R₀ ⟶ B)
    (qLimit : R₀ ⟶ cB.pt) (hq : ∀ i, q.app i ≫ cB.ι.app i = qLimit)
    (M : ModuleCat.{u} R₀) [Module.FinitePresentation R₀ M]
    (hfp : ∀ i, (p.app i).hom.FinitePresentation)
    (hfpLimit : pLimit.hom.FinitePresentation)
    (hpush : ∀ i j (h : i ≤ j),
      IsPushout (A.map (homOfLE h)) (p.app i) (p.app j) (B.map (homOfLE h)))
    (hflat : letI : Algebra R₀ cB.pt := qLimit.hom.toAlgebra
      letI := Module.compHom (cB.pt ⊗[R₀] M) pLimit.hom
      Module.Flat cA.pt (cB.pt ⊗[R₀] M)) :
    ∃ i : α, letI : Algebra R₀ (B.obj i) := (q.app i).hom.toAlgebra
      letI := Module.compHom (B.obj i ⊗[R₀] M) (p.app i).hom
      Module.Flat (A.obj i) (B.obj i ⊗[R₀] M) := by
  let : Algebra R₀ cB.pt := qLimit.hom.toAlgebra
  let (i : α) : Algebra R₀ (B.obj i) := (q.app i).hom.toAlgebra
  let : Algebra cA.pt cB.pt := pLimit.hom.toAlgebra
  let (i : α) : Algebra (A.obj i) (B.obj i) := (p.app i).hom.toAlgebra
  let a (i j : α) (h : i ≤ j) := (A.map (homOfLE h)).hom
  let b (i j : α) (h : i ≤ j) : B.obj i →ₐ[R₀] B.obj j :=
    { __ := (B.map (homOfLE h)).hom
      commutes' := fun r ↦
        (ConcreteCategory.congr_hom (q.naturality (homOfLE h)) r).symm }
  let g (i : α) : B.obj i →ₐ[R₀] cB.pt :=
    { __ := (cB.ι.app i).hom
      commutes' := fun r ↦ ConcreteCategory.congr_hom (hq i) r }
  have hcol : IsDirectedColimit (fun i ↦ B.obj i) b cB.pt g :=
    isDirectedColimit_of_ringCocone B cB b g (fun _ _ _ ↦ rfl) (fun _ ↦ rfl) hcB
  have : DirectedSystem (fun i ↦ A.obj i) (fun i j h ↦ a i j h) :=
    ⟨fun i x ↦ ConcreteCategory.congr_hom (A.map_id i) x, fun i j k hjk hij x ↦
      (ConcreteCategory.congr_hom (A.map_comp (homOfLE hjk) (homOfLE hij)) x).symm⟩
  have : Algebra.FinitePresentation cA.pt cB.pt := hfpLimit
  obtain ⟨i, hi⟩ := tensor_module_eventually_flat (fun i ↦ A.obj i) (fun i ↦ B.obj i) M a b
    (fun i j h ↦ CommRingCat.hom_ext_iff.mp (p.naturality (homOfLE h)).symm)
    (fun i ↦ (cA.ι.app i).hom) (fun i j h x ↦ ConcreteCategory.congr_hom (cA.w (homOfLE h)) x)
    (ring_colimit_surjective A cA hcA) (ring_colimit_eventually_zero A cA hcA) g hcol
    (fun i ↦ CommRingCat.hom_ext_iff.mp (hp i)) hpush hflat hfp
  exact ⟨i, hi i le_rfl⟩

/-- A quasi-coherent module on an affine scheme is flat over an affine scheme if and only if its
module of global sections is flat over the ring of the target. -/
private theorem flatOver_iff_flat_sections
    {X S : Scheme.{u}} [IsAffine X] [IsAffine S] (f : X ⟶ S)
    (F : X.Modules) [F.IsQuasicoherent] :
    IsFlatOver f.toLRSHom.toShHom F ↔
      (letI : Module Γ(S, ⊤) Γ(F, ⊤) :=
        Module.compHom _ (f.appLE ⊤ ⊤ (by simp)).hom
       Module.Flat Γ(S, ⊤) Γ(F, ⊤)) := by
  let : Module Γ(S, ⊤) Γ(F, ⊤) :=
    Module.compHom _ (f.appLE ⊤ ⊤ (by simp)).hom
  refine ⟨fun hF ↦ ?_, fun hM ↦ ?_⟩
  · have hcrit : ∀ (U : X.Opens) (_ : IsAffineOpen U) (V : S.Opens)
        (_ : IsAffineOpen V) (hUV : U ≤ f ⁻¹ᵁ V),
        let : Module Γ(S, V) Γ(F, U) :=
          Module.compHom _ (f.appLE V U hUV).hom
        Module.Flat Γ(S, V) Γ(F, U) :=
      ((isFlatOver_tfae f F).out 1 2).mp hF
    exact hcrit ⊤ (isAffineOpen_top X) ⊤ (isAffineOpen_top S) (by simp)
  · have hiff :
        (∃ (J : Type u) (V : J → S.Opens), TopologicalSpace.IsOpenCover V ∧
          (∀ j, IsAffineOpen (V j)) ∧
          ∀ j, ∃ (I : Type u) (U : I → X.Opens) (hU : (⨆ i, U i) = f ⁻¹ᵁ V j),
            (∀ i, IsAffineOpen (U i)) ∧
            ∀ i, let hUV : U i ≤ f ⁻¹ᵁ V j := (le_iSup U i).trans hU.le
                 let : Module Γ(S, V j) Γ(F, U i) :=
                   Module.compHom _ (f.appLE (V j) (U i) hUV).hom
                 Module.Flat Γ(S, V j) Γ(F, U i)) ↔
          IsFlatOver f.toLRSHom.toShHom F :=
      (isFlatOver_tfae f F).out 4 1 rfl rfl
    refine hiff.mp ⟨PUnit, fun _ ↦ ⊤, TopologicalSpace.IsOpenCover.mk (by simp),
      fun _ ↦ isAffineOpen_top S, fun _ ↦ ⟨PUnit, fun _ ↦ ⊤, by simp,
        fun _ ↦ isAffineOpen_top X, fun _ ↦ by simpa using hM⟩⟩

/-- The global sections of the pullback of a quasi-coherent module along a morphism of affine
schemes are the base change of its global sections. -/
private noncomputable def affinePullbackSectionsIso
    {X T : Scheme.{u}} [IsAffine X] [IsAffine T]
    (q : T ⟶ X) (F : X.Modules) [F.IsQuasicoherent] :
    (moduleSpecΓFunctor (R := CommRingCat.of Γ(T, ⊤))).obj
        ((Scheme.Modules.pullback (T.isoSpec.inv)).obj
          ((Scheme.Modules.pullback q).obj F)) ≅
    (ModuleCat.extendScalars q.appTop.hom).obj
        ((moduleSpecΓFunctor (R := CommRingCat.of Γ(X, ⊤))).obj
          ((Scheme.Modules.pullback (X.isoSpec.inv)).obj F)) := by
  haveI : ((Scheme.Modules.pullback (X.isoSpec.inv)).obj F).IsQuasicoherent :=
    DCAG.Modules.instIsQuasicoherentPullbackObj X.isoSpec.inv F
  have eMid :
      (Scheme.Modules.pullback (T.isoSpec.inv ≫ q)).obj F ≅
        (Scheme.Modules.pullback (Spec.map q.appTop ≫ X.isoSpec.inv)).obj F := by
    rw [← Scheme.isoSpec_inv_naturality q]
  let e :
      (Scheme.Modules.pullback (T.isoSpec.inv)).obj
          ((Scheme.Modules.pullback q).obj F) ≅
        (Scheme.Modules.pullback (Spec.map q.appTop)).obj
          ((Scheme.Modules.pullback (X.isoSpec.inv)).obj F) :=
    (Scheme.Modules.pullbackComp T.isoSpec.inv q).app F ≪≫ eMid ≪≫
      ((Scheme.Modules.pullbackComp (Spec.map q.appTop) X.isoSpec.inv).app F).symm
  exact (moduleSpecΓFunctor (R := CommRingCat.of Γ(T, ⊤))).mapIso e ≪≫
    specPullbackSectionsIso (CommRingCat.of Γ(X, ⊤))
      (CommRingCat.of Γ(T, ⊤)) q.appTop
      ((Scheme.Modules.pullback (X.isoSpec.inv)).obj F)

section Stalks

open TopologicalSpace

/-- An isomorphism of schemes maps `inv j x` to `x`. -/
private theorem apply_inv_apply_of_isIso {W X : Scheme.{u}} (j : W ⟶ X) [IsIso j] (x : X) :
    j (inv j x) = x :=
  congrArg (fun k : X ⟶ X ↦ k x) (IsIso.inv_hom_id j)

private theorem isFlatOverAt_pullback_open_iff
    {W X S : Scheme.{u}} (j : W ⟶ X) [IsOpenImmersion j]
    (f : X ⟶ S) (F : X.Modules) (w : W) :
    IsFlatOverAt (j ≫ f).toLRSHom.toShHom
        ((Scheme.Modules.pullback j).obj F) w ↔
      IsFlatOverAt f.toLRSHom.toShHom F (j w) :=
  (flatOverAt_iff_of_iso (j ≫ f)
    ((Scheme.Modules.restrictFunctorIsoPullback j).app F).symm w).trans
      (AlgebraicGeometry.isFlatOverAt_restrict_iff j f F w)

private theorem isFlatOver_pullback_iso_iff
    {W X S : Scheme.{u}} (j : W ⟶ X) [IsIso j]
    (f : X ⟶ S) (F : X.Modules) :
    IsFlatOver (j ≫ f).toLRSHom.toShHom
        ((Scheme.Modules.pullback j).obj F) ↔
      IsFlatOver f.toLRSHom.toShHom F := by
  refine ⟨fun h x ↦ ?_, fun h w ↦ (isFlatOverAt_pullback_open_iff j f F w).mpr (h _)⟩
  simpa only [apply_inv_apply_of_isIso] using
    (isFlatOverAt_pullback_open_iff j f F (inv j x)).mp (h _)

private theorem isFlatOverAt_chart_iff
    {U V X Y : Scheme.{u}} (a : U ⟶ X) (b : V ⟶ Y)
    [IsOpenImmersion a] [IsOpenImmersion b]
    (f : X ⟶ Y) (p : U ⟶ V) (hp : p ≫ b = a ≫ f)
    (F : X.Modules) [F.IsQuasicoherent] (x : U) :
    IsFlatOverAt p.toLRSHom.toShHom ((Scheme.Modules.pullback a).obj F) x ↔
      IsFlatOverAt f.toLRSHom.toShHom F (a x) := by
  have : ((Scheme.Modules.pullback a).obj F).IsQuasicoherent :=
    DCAG.Modules.instIsQuasicoherentPullbackObj a F
  rw [← isFlatOverAt_comp_iff_of_etale p b
    ((Scheme.Modules.pullback a).obj F) x, hp]
  exact isFlatOverAt_pullback_open_iff a f F x

end Stalks

/-- The base changes `Z ×_S X ⟶ Z ×_S Y` of `f : X ⟶ Y`, natural in the scheme `Z` over `S`. -/
private noncomputable def baseChangeNatTrans
    {S : Scheme.{u}} {X Y : Over S} (f : X ⟶ Y) :
    Over.pullback X.hom ⋙ Over.forget X.left ⟶
      Over.pullback Y.hom ⋙ Over.forget Y.left where
  app Z := baseChangeMap Z.hom X Y f
  naturality A B g :=
    (baseChangeTransition_isPullback B.hom A.hom g.left g.w X Y f).w.symm

@[simp]
private theorem baseChangeNatTrans_app
    {S : Scheme.{u}} {X Y : Over S} (f : X ⟶ Y) (Z : Over S) :
    (baseChangeNatTrans f).app Z = baseChangeMap Z.hom X Y f :=
  rfl

private theorem baseChangeNatTrans_equifibered
    {S : Scheme.{u}} {X Y : Over S} (f : X ⟶ Y) :
    NatTrans.Equifibered (baseChangeNatTrans f) := by
  intro A B g
  apply IsPullback.of_bot (v₂₁ := pullback.fst A.hom Y.hom)
    (v₂₂ := pullback.fst B.hom Y.hom)
  · simp only [baseChangeNatTrans_app, baseChangeMap_fst]
    exact (overPullback_map_isPullback X.hom g).flip
  · exact (baseChangeNatTrans f).naturality g
  · exact (overPullback_map_isPullback Y.hom g).flip

private theorem isFlatOver_baseChangeNatTrans_iff
    {S T : Scheme.{u}} (g : T ⟶ S) (X Y : Over S) (f : X ⟶ Y)
    (F : X.left.Modules) [F.IsQuasicoherent] :
    IsFlatOver ((baseChangeNatTrans f).app (Over.mk g)).toLRSHom.toShHom
        ((Scheme.Modules.pullback (pullback.snd g X.hom)).obj F) ↔
      IsFlatOver ((Over.pullback g).map f).left.toLRSHom.toShHom
        ((Scheme.Modules.pullback (pullback.fst X.hom g)).obj F) := by
  let a := (pullbackSymmetry X.hom g).hom
  let b := (pullbackSymmetry Y.hom g).hom
  let f' := (baseChangeNatTrans f).app (Over.mk g)
  let F' := (Scheme.Modules.pullback (pullback.snd g X.hom)).obj F
  have : IsIso a := inferInstance
  have : IsIso b := inferInstance
  have : F'.IsQuasicoherent :=
    DCAG.Modules.instIsQuasicoherentPullbackObj (pullback.snd g X.hom) F
  have hp : ((Over.pullback g).map f).left ≫ b = a ≫ f' := by
    apply pullback.hom_ext <;>
      simp [a, b, f', baseChangeNatTrans_app, baseChangeMap, Over.pullback_map_left]
  have eq : a ≫ pullback.snd g X.hom = pullback.fst X.hom g := by
    simp [a]
  let ei : (Scheme.Modules.pullback a).obj F' ≅
      (Scheme.Modules.pullback (pullback.fst X.hom g)).obj F :=
    (Scheme.Modules.pullbackComp a (pullback.snd g X.hom)).app F ≪≫
      (by rw [eq])
  rw [← isFlatOver_iff_of_iso ((Over.pullback g).map f).left ei]
  refine ⟨fun h x ↦
    (isFlatOverAt_chart_iff a b f' ((Over.pullback g).map f).left hp F' x).mpr (h (a x)),
    fun h y ↦ ?_⟩
  have hy := apply_inv_apply_of_isIso a y
  change IsFlatOverAt f'.toLRSHom.toShHom F' y
  have ht := (isFlatOverAt_chart_iff a b f' ((Over.pullback g).map f).left hp F'
    (inv a y)).mp (h (inv a y))
  rw [hy] at ht
  exact ht

private theorem isFlatOver_baseChangeNatTrans_of_hom
    {S : Scheme.{u}} {X Y : Over S} (f : X ⟶ Y)
    (F : X.left.Modules) [F.IsQuasicoherent]
    {A B : Over S} (g : A ⟶ B)
    (hflat : IsFlatOver ((baseChangeNatTrans f).app B).toLRSHom.toShHom
      ((Scheme.Modules.pullback (pullback.snd B.hom X.hom)).obj F)) :
    IsFlatOver ((baseChangeNatTrans f).app A).toLRSHom.toShHom
      ((Scheme.Modules.pullback (pullback.snd A.hom X.hom)).obj F) := by
  let a := ((Over.pullback X.hom).map g).left
  let G := (Scheme.Modules.pullback (pullback.snd B.hom X.hom)).obj F
  have : G.IsQuasicoherent :=
    DCAG.Modules.instIsQuasicoherentPullbackObj (pullback.snd B.hom X.hom) F
  have ha : a ≫ pullback.snd B.hom X.hom = pullback.snd A.hom X.hom := by
    simp only [a, Over.pullback_map_left, Over.pullback_obj_left, pullback.lift_snd]
  let ei : (Scheme.Modules.pullback a).obj G ≅
      (Scheme.Modules.pullback (pullback.snd A.hom X.hom)).obj F :=
    (Scheme.Modules.pullbackComp a (pullback.snd B.hom X.hom)).app F ≪≫
      (by rw [ha])
  exact (isFlatOver_iff_of_iso _ ei).mp
    (pullback_isFlatOver (baseChangeNatTrans_equifibered f g) G hflat)

private theorem isFlatOverAt_baseChange_chart_iff
    {S T : Scheme.{u}} (g : T ⟶ S) {U V X Y : Over S}
    (a : U ⟶ X) (b : V ⟶ Y) (f : X ⟶ Y) (p : U ⟶ V)
    [IsOpenImmersion a.left] [IsOpenImmersion b.left]
    (hp : p ≫ b = a ≫ f) (F : X.left.Modules) [F.IsQuasicoherent]
    (x : ((Over.pullback g).obj U).left) :
    IsFlatOverAt ((Over.pullback g).map p).left.toLRSHom.toShHom
        ((Scheme.Modules.pullback (pullback.fst U.hom g)).obj
          ((Scheme.Modules.pullback a.left).obj F)) x ↔
      IsFlatOverAt ((Over.pullback g).map f).left.toLRSHom.toShHom
        ((Scheme.Modules.pullback (pullback.fst X.hom g)).obj F)
        (((Over.pullback g).map a).left x) := by
  let a' := ((Over.pullback g).map a).left
  let b' := ((Over.pullback g).map b).left
  let G := (Scheme.Modules.pullback (pullback.fst X.hom g)).obj F
  have : G.IsQuasicoherent :=
    DCAG.Modules.instIsQuasicoherentPullbackObj (pullback.fst X.hom g) F
  have : IsOpenImmersion a' :=
    MorphismProperty.overPullbackMap (P := @IsOpenImmersion) g a inferInstance
  have : IsOpenImmersion b' :=
    MorphismProperty.overPullbackMap (P := @IsOpenImmersion) g b inferInstance
  have ha : a' ≫ pullback.fst X.hom g = pullback.fst U.hom g ≫ a.left := by
    simp only [a', Over.pullback_map_left, Over.pullback_obj_left, pullback.lift_fst]
  let ei : (Scheme.Modules.pullback a').obj G ≅
      (Scheme.Modules.pullback (pullback.fst U.hom g)).obj
        ((Scheme.Modules.pullback a.left).obj F) :=
    (Scheme.Modules.pullbackComp a' (pullback.fst X.hom g)).app F ≪≫
      (by rw [ha]) ≪≫
      ((Scheme.Modules.pullbackComp (pullback.fst U.hom g) a.left).app F).symm
  rw [← flatOverAt_iff_of_iso ((Over.pullback g).map p).left ei x]
  apply isFlatOverAt_chart_iff a' b' ((Over.pullback g).map f).left
    ((Over.pullback g).map p).left _ G x
  have he := congrArg (fun t : U ⟶ Y ↦ (Over.pullback g).map t) hp
  simp only [Functor.map_comp] at he
  exact congrArg Over.Hom.left he

private theorem flatOver_iff_flat_affineSections
    {X Y : Scheme.{u}} [IsAffine X] [IsAffine Y] (f : X ⟶ Y)
    (F : X.Modules) [F.IsQuasicoherent] :
    IsFlatOver f.toLRSHom.toShHom F ↔
      (let M := (moduleSpecΓFunctor (R := Γ(X, ⊤))).obj
        ((Scheme.Modules.pullback X.isoSpec.inv).obj F)
       letI : Module Γ(Y, ⊤) M := Module.compHom M f.appTop.hom
       Module.Flat Γ(Y, ⊤) M) := by
  let G := (Scheme.Modules.pullback X.isoSpec.inv).obj F
  have : G.IsQuasicoherent :=
    DCAG.Modules.instIsQuasicoherentPullbackObj X.isoSpec.inv F
  rw [← isFlatOver_pullback_iso_iff X.isoSpec.inv f F,
    flatOver_iff_flat_sections]
  let M := (moduleSpecΓFunctor (R := Γ(X, ⊤))).obj G
  have hm : Module.compHom Γ(G, ⊤) ((X.isoSpec.inv ≫ f).appLE ⊤ ⊤ (by simp)).hom =
      Module.compHom M f.appTop.hom := by
    apply Module.ext'
    intro r m
    change ((X.isoSpec.inv ≫ f).appLE ⊤ ⊤ (by simp)).hom r • m = _
    have h : (X.isoSpec.inv ≫ f).appLE ⊤ ⊤ (by simp) =
        f.appTop ≫ (Scheme.ΓSpecIso Γ(X, ⊤)).inv := by
      change (X.isoSpec.inv ≫ f).appTop = _
      rw [Scheme.Hom.comp_appTop, DCAG.RelativeSpec.isoSpec_inv_appTop]
    exact congrArg (fun k ↦ k.hom r • m) h
  change @Module.Flat _ _ _ _ (Module.compHom Γ(G, ⊤)
      ((X.isoSpec.inv ≫ f).appLE ⊤ ⊤ (by simp)).hom) ↔
    @Module.Flat _ _ _ _ (Module.compHom M f.appTop.hom)
  exact hm ▸ Iff.rfl

private theorem flatOver_pullback_iff_flat_tensor
    {X T V : Scheme.{u}} [IsAffine X] [IsAffine T] [IsAffine V]
    (q : T ⟶ X) (f : T ⟶ V) (F : X.Modules) [F.IsQuasicoherent] :
    IsFlatOver f.toLRSHom.toShHom ((Scheme.Modules.pullback q).obj F) ↔
      (let M := (moduleSpecΓFunctor (R := Γ(X, ⊤))).obj
        ((Scheme.Modules.pullback X.isoSpec.inv).obj F)
       letI := q.appTop.hom.toAlgebra
       letI := Module.compHom (Γ(T, ⊤) ⊗[Γ(X, ⊤)] M) f.appTop.hom
       Module.Flat Γ(V, ⊤) (Γ(T, ⊤) ⊗[Γ(X, ⊤)] M)) := by
  have : ((Scheme.Modules.pullback q).obj F).IsQuasicoherent :=
    DCAG.Modules.instIsQuasicoherentPullbackObj q F
  rw [flatOver_iff_flat_affineSections]
  let := q.appTop.hom.toAlgebra
  let := f.appTop.hom.toAlgebra
  let M := (moduleSpecΓFunctor (R := Γ(X, ⊤))).obj
    ((Scheme.Modules.pullback X.isoSpec.inv).obj F)
  let N := (moduleSpecΓFunctor (R := Γ(T, ⊤))).obj
    ((Scheme.Modules.pullback T.isoSpec.inv).obj ((Scheme.Modules.pullback q).obj F))
  let : Module Γ(V, ⊤) N := Module.compHom N f.appTop.hom
  let : Module Γ(V, ⊤) (Γ(T, ⊤) ⊗[Γ(X, ⊤)] M) :=
    Module.compHom _ f.appTop.hom
  let : IsScalarTower Γ(V, ⊤) Γ(T, ⊤) N :=
    IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let : IsScalarTower Γ(V, ⊤) Γ(T, ⊤) (Γ(T, ⊤) ⊗[Γ(X, ⊤)] M) :=
    IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let e : N ≃ₗ[Γ(T, ⊤)] (Γ(T, ⊤) ⊗[Γ(X, ⊤)] M) :=
    (affinePullbackSectionsIso q F).toLinearEquiv
  -- The comparison is `Γ(T, ⊤)`-linear, hence `Γ(V, ⊤)`-linear through the scalar tower.
  let e' : N ≃ₗ[Γ(V, ⊤)] (Γ(T, ⊤) ⊗[Γ(X, ⊤)] M) :=
    { toFun := e
      invFun := e.symm
      left_inv := e.left_inv
      right_inv := e.right_inv
      map_add' := e.map_add
      map_smul' := fun c x ↦ by
        change e (f.appTop.hom c • x) = f.appTop.hom c • e x
        exact e.map_smul _ _ }
  exact Module.Flat.equiv_iff e'

/-- The global sections of a module of finite presentation on an affine scheme are a module of
finite presentation. -/
private theorem finitePresentation_moduleSpecΓFunctor_obj {X : Scheme.{u}} [IsAffine X]
    (F : X.Modules) [F.IsQuasicoherent] [F.IsFinitePresentation] :
    Module.FinitePresentation Γ(X, ⊤) ((moduleSpecΓFunctor (R := Γ(X, ⊤))).obj
      ((Scheme.Modules.pullback X.isoSpec.inv).obj F)) := by
  have : ((Scheme.Modules.pullback X.isoSpec.inv).obj F).IsQuasicoherent :=
    DCAG.Modules.instIsQuasicoherentPullbackObj X.isoSpec.inv F
  have : ((Scheme.Modules.pullback X.isoSpec.inv).obj F).IsFinitePresentation :=
    DCAG.AlgebraicGeometry.ModuleLimits.isFinitePresentation_pullback X.isoSpec.inv F
  exact finitePresentation_sections_of_affine _

/-- Let `fLimit : cX.pt ⟶ cY.pt` be the limit of morphisms of affine schemes of finite presentation
that are base changes of each other. If the pullback of a module `F` of finite presentation is flat
over `cY.pt`, then it is flat at a stage. -/
private theorem eventually_isFlatOver_affine_diagram
    {J : Type v} [Category.{w} J]
    {α : Type u} [PartialOrder α] [Nonempty α] [IsDirected α (· ≤ ·)]
    (e : α ⥤ Jᵒᵖ)
    (X Y : J ⥤ Scheme.{u}) (cX : Cone X) (cY : Cone Y)
    [∀ j, IsAffine (X.obj j)] [∀ j, IsAffine (Y.obj j)]
    [IsAffine cX.pt] [IsAffine cY.pt]
    (hcX : IsColimit ((Scheme.Γ.mapCocone cX.op).whisker e))
    (hcY : IsColimit ((Scheme.Γ.mapCocone cY.op).whisker e))
    (f : X ⟶ Y) (fLimit : cX.pt ⟶ cY.pt)
    (hf : ∀ j, cX.π.app j ≫ f.app j = fLimit ≫ cY.π.app j)
    (X₀ : Scheme.{u}) [IsAffine X₀]
    (q : X ⟶ (Functor.const J).obj X₀) (qLimit : cX.pt ⟶ X₀)
    (hq : ∀ j, cX.π.app j ≫ q.app j = qLimit)
    (F : X₀.Modules) [F.IsQuasicoherent] [F.IsFinitePresentation]
    [∀ j, LocallyOfFinitePresentation (f.app j)] [LocallyOfFinitePresentation fLimit]
    (hpush : NatTrans.Equifibered f)
    (hflat : IsFlatOver fLimit.toLRSHom.toShHom ((Scheme.Modules.pullback qLimit).obj F)) :
    ∃ j, IsFlatOver (f.app j).toLRSHom.toShHom
      ((Scheme.Modules.pullback (q.app j)).obj F) := by
  let p : e ⋙ Y.op ⋙ Scheme.Γ ⟶ e ⋙ X.op ⋙ Scheme.Γ :=
    Functor.whiskerLeft e (Functor.whiskerRight (NatTrans.op f) Scheme.Γ)
  let r : (Functor.const α).obj Γ(X₀, ⊤) ⟶ e ⋙ X.op ⋙ Scheme.Γ :=
    { app i := (q.app (e.obj i).unop).appTop
      naturality i j h := by
        change 𝟙 _ ≫ (q.app (e.obj j).unop).appTop =
          (q.app (e.obj i).unop).appTop ≫ (X.map (e.map h).unop).appTop
        rw [← Scheme.Hom.comp_appTop, q.naturality, Category.id_comp]
        exact congrArg Scheme.Hom.appTop (Category.comp_id _).symm }
  have := finitePresentation_moduleSpecΓFunctor_obj F
  obtain ⟨i, hi⟩ := eventually_flat_tensor_of_cocones _ _ _ _ hcY hcX p fLimit.appTop
    (fun i ↦ by
      change (f.app (e.obj i).unop).appTop ≫ (cX.π.app (e.obj i).unop).appTop =
        (cY.π.app (e.obj i).unop).appTop ≫ fLimit.appTop
      simpa only [← Scheme.Hom.comp_appTop] using
        congrArg Scheme.Hom.appTop (hf (e.obj i).unop))
    Γ(X₀, ⊤) r qLimit.appTop
    (fun i ↦ (Scheme.Hom.comp_appTop _ _).symm.trans (congrArg Scheme.Hom.appTop (hq _)))
    ((moduleSpecΓFunctor (R := Γ(X₀, ⊤))).obj ((Scheme.Modules.pullback X₀.isoSpec.inv).obj F))
    (fun i ↦ (f.app (e.obj i).unop).finitePresentation_appTop)
    fLimit.finitePresentation_appTop
    (fun i j h ↦ (isPushout_appTop_of_isPullback (hpush (e.map (homOfLE h)).unop)).flip)
    ((flatOver_pullback_iff_flat_tensor qLimit fLimit F).mp hflat)
  have : IsAffine (((Functor.const J).obj X₀).obj (e.obj i).unop) :=
    inferInstanceAs (IsAffine X₀)
  exact ⟨(e.obj i).unop, (flatOver_pullback_iff_flat_tensor (q.app (e.obj i).unop)
    (f.app (e.obj i).unop) F).mpr hi⟩

/-- The statement of `eventually_isFlatOver_modulePullback` for a morphism of affine schemes. -/
private theorem eventually_isFlatOver_affine_baseChange
    {I : Type v} [Category.{w} I] [IsCofiltered I] [EssentiallySmall.{u} I]
    (D : I ⥤ Scheme.{u}) (c : Cone D) (hc : IsLimit c)
    [∀ {i j : I} (e : i ⟶ j), IsAffineHom (D.map e)]
    (i : I) (X Y : Over (D.obj i)) [IsAffine X.left] [IsAffine Y.left]
    (f : X ⟶ Y) [LocallyOfFinitePresentation f.left]
    (F : X.left.Modules) [F.IsQuasicoherent] [F.IsFinitePresentation]
    (hflat : IsFlatOver ((Over.pullback (c.π.app i)).map f).left.toLRSHom.toShHom
      ((Scheme.Modules.pullback (pullback.fst X.hom (c.π.app i))).obj F)) :
    ∃ (j : I) (g : j ⟶ i), IsFlatOver
      ((Over.pullback (D.map g)).map f).left.toLRSHom.toShHom
      ((Scheme.Modules.pullback (pullback.fst X.hom (D.map g))).obj F) := by
  let c₀ := (Over.conePost D i).obj c
  have (Z : Over (D.obj i)) [IsAffine Z.left] (a : Over i) :
      IsAffine ((baseChangeDiagram D i Z).obj a) := isAffine_baseChangeDiagram_obj D i Z a
  have (Z : Over (D.obj i)) [IsAffine Z.left] : IsAffine (baseChangeCone D c i Z).pt :=
    have {a b : Over i} (g : a ⟶ b) := isAffineHom_baseChangeDiagram_map D i Z g
    Scheme.isAffine_of_isLimit _ (baseChangeConeIsLimit D hc i Z)
  let q : baseChangeDiagram D i X ⟶ (Functor.const (Over i)).obj X.left :=
    { app a := pullback.snd (D.map a.hom) X.hom
      naturality _ _ _ := by
        dsimp [Over.pullback]
        exact pullback.lift_snd _ _ _ }
  have (g : Over (D.obj i)) : LocallyOfFinitePresentation ((baseChangeNatTrans f).app g) :=
    MorphismProperty.of_isPullback (P := @LocallyOfFinitePresentation)
      (baseChangeMap_isPullback g.hom X Y f).flip inferInstance
  have (a : Over i) : LocallyOfFinitePresentation
      ((Functor.whiskerLeft (Over.post D) (baseChangeNatTrans f)).app a) :=
    this ((Over.post D).obj a)
  obtain ⟨α, _, _, _, e, he⟩ : ∃ (α : Type u) (_ : PartialOrder α) (_ : IsDirected α (· ≤ ·))
    (_ : Nonempty α) (e : α ⥤ (Over i)ᵒᵖ), e.Final := exists_directed_cofinal_over i
  obtain ⟨hcX⟩ := nonempty_isColimit_whisker_sections_baseChange D c hc i X e
  obtain ⟨hcY⟩ := nonempty_isColimit_whisker_sections_baseChange D c hc i Y e
  obtain ⟨a, ha⟩ := eventually_isFlatOver_affine_diagram e _ _ _ _ hcX hcY
    (Functor.whiskerLeft (Over.post D) (baseChangeNatTrans f)) ((baseChangeNatTrans f).app c₀.pt)
    (fun a ↦ (baseChangeNatTrans f).naturality (c₀.π.app a))
    X.left q (pullback.snd (c.π.app i) X.hom) (fun a ↦ by
      dsimp [q, c₀, Over.pullback]
      exact pullback.lift_snd _ _ _) F
    ((baseChangeNatTrans_equifibered f).whiskerLeft (Over.post D))
    ((isFlatOver_baseChangeNatTrans_iff (c.π.app i) X Y f F).mpr hflat)
  exact ⟨a.left, a.hom, (isFlatOver_baseChangeNatTrans_iff (D.map a.hom) X Y f F).mp ha⟩

/-- `eventually_isFlatOver_modulePullback` for a morphism covered by finitely many morphisms
`p j : U j ⟶ V j` of affine schemes. -/
private theorem eventually_isFlatOver_of_charts
    {I : Type v} [Category.{w} I] [IsCofiltered I] [EssentiallySmall.{u} I]
    (D : I ⥤ Scheme.{u}) (c : Cone D) (hc : IsLimit c)
    [∀ {i j : I} (e : i ⟶ j), IsAffineHom (D.map e)] (i : I) {X Y : Over (D.obj i)} (f : X ⟶ Y)
    {κ : Type*} [Finite κ] (U V : κ → Over (D.obj i)) [∀ j, IsAffine (U j).left]
    [∀ j, IsAffine (V j).left] (a : ∀ j, U j ⟶ X) (b : ∀ j, V j ⟶ Y) (p : ∀ j, U j ⟶ V j)
    [∀ j, IsOpenImmersion (a j).left] [∀ j, IsOpenImmersion (b j).left]
    [∀ j, LocallyOfFinitePresentation (p j).left] (hp : ∀ j, p j ≫ b j = a j ≫ f)
    (ha : ∀ x : X.left, ∃ j y, (a j).left y = x)
    (F : X.left.Modules) [F.IsQuasicoherent] [F.IsFinitePresentation]
    (hflat : IsFlatOver ((Over.pullback (c.π.app i)).map f).left.toLRSHom.toShHom
      ((Scheme.Modules.pullback (pullback.fst X.hom (c.π.app i))).obj F)) :
    ∃ (j : I) (g : j ⟶ i), IsFlatOver ((Over.pullback (D.map g)).map f).left.toLRSHom.toShHom
      ((Scheme.Modules.pullback (pullback.fst X.hom (D.map g))).obj F) := by
  let G (j : κ) := (Scheme.Modules.pullback (a j).left).obj F
  have (j : κ) : (G j).IsQuasicoherent := DCAG.Modules.instIsQuasicoherentPullbackObj (a j).left F
  have (j : κ) : (G j).IsFinitePresentation :=
    DCAG.AlgebraicGeometry.ModuleLimits.isFinitePresentation_pullback (a j).left F
  obtain ⟨A, hA⟩ := common_stage_of_finite i (fun A j ↦
    IsFlatOver ((baseChangeNatTrans (p j)).app ((Over.post D).obj A)).toLRSHom.toShHom
      ((Scheme.Modules.pullback (pullback.snd (D.map A.hom) (U j).hom)).obj (G j)))
    (fun g j ↦ isFlatOver_baseChangeNatTrans_of_hom (p j) (G j) ((Over.post D).map g))
    fun j ↦ by
      obtain ⟨k, g, hg⟩ := eventually_isFlatOver_affine_baseChange D c hc i (U j) (V j) (p j) (G j)
        fun x ↦ (isFlatOverAt_baseChange_chart_iff (c.π.app i) (a j) (b j) f (p j) (hp j) F x).mpr
          (hflat _)
      exact ⟨Over.mk g, (isFlatOver_baseChangeNatTrans_iff (D.map g) _ _ (p j) (G j)).mpr hg⟩
  refine ⟨A.left, A.hom, fun x ↦ ?_⟩
  obtain ⟨j, y, hy⟩ := ha ((pullback.fst X.hom (D.map A.hom)) x)
  obtain ⟨z, hz, rfl⟩ := Scheme.exists_preimage_of_isPullback
    (overPullback_map_isPullback (D.map A.hom) (a j)) y x hy
  exact (isFlatOverAt_baseChange_chart_iff (D.map A.hom) (a j) (b j) f (p j) (hp j) F z).mp
    ((isFlatOver_baseChangeNatTrans_iff (D.map A.hom) _ _ (p j) (G j)).mp (hA j) z)

/-- A quasi-coherent module of finite presentation at one stage of a cofiltered inverse system that
becomes flat over the base-changed target at the limit is flat over it at some later stage. -/
@[stacks 05LY, ega "IV 11.2.6" "(ii)"]
theorem eventually_isFlatOver_modulePullback
    {I : Type v} [Category.{w} I] [IsCofiltered I] [EssentiallySmall.{u} I]
    (D : I ⥤ Scheme.{u}) (c : Cone D) (hc : IsLimit c)
    [∀ {i j : I} (e : i ⟶ j), IsAffineHom (D.map e)]
    [∀ i : I, CompactSpace (D.obj i)]
    [∀ i : I, QuasiSeparatedSpace (D.obj i)]
    (i : I) (X Y : Over (D.obj i))
    (hX : FinitePresentation X.hom) (hY : FinitePresentation Y.hom)
    (f : X ⟶ Y)
    (F : SheafOfModules.{u} (structureSheafRing X.left.toRingedSpace))
    [F.IsQuasicoherent] [F.IsFinitePresentation]
    (hflat : IsFlatOver
      ((Over.pullback (c.π.app i)).map f).left.toLRSHom.toShHom
      ((modulePullback
        (pullback.fst X.hom (c.π.app i)).toLRSHom.toShHom).obj F)) :
    ∃ (j : I) (e : j ⟶ i), IsFlatOver
      ((Over.pullback (D.map e)).map f).left.toLRSHom.toShHom
      ((modulePullback
        (pullback.fst X.hom (D.map e)).toLRSHom.toShHom).obj F) := by
  have : CompactSpace X.left :=
    @QuasiCompact.compactSpace_of_compactSpace _ _ X.hom hX.2.1 inferInstance
  have : LocallyOfFinitePresentation (f.left ≫ Y.hom) := (Over.w f).symm ▸ hX.1
  have := hY.1
  have : LocallyOfFinitePresentation f.left := locallyOfFinitePresentation_of_comp f.left Y.hom
  obtain ⟨C, _, _, V, b, p, _, _, hp⟩ := exists_finite_affine_charts f.left
  let U₀ (j : C.I₀) : Over (D.obj i) := Over.mk (C.f j ≫ X.hom)
  let V₀ (j : C.I₀) : Over (D.obj i) := Over.mk (b j ≫ Y.hom)
  let a₀ (j : C.I₀) : U₀ j ⟶ X := Over.homMk (C.f j)
  let b₀ (j : C.I₀) : V₀ j ⟶ Y := Over.homMk (b j)
  let p₀ (j : C.I₀) : U₀ j ⟶ V₀ j := Over.homMk (p j) (by
    change p j ≫ b j ≫ Y.hom = C.f j ≫ X.hom
    rw [← Category.assoc, hp, Category.assoc, Over.w])
  have (j : C.I₀) : IsAffine (U₀ j).left := inferInstanceAs (IsAffine (C.X j))
  have (j : C.I₀) : IsAffine (V₀ j).left := inferInstanceAs (IsAffine (V j))
  have (j : C.I₀) : IsOpenImmersion (a₀ j).left := C.map_prop j
  have (j : C.I₀) : IsOpenImmersion (b₀ j).left := inferInstanceAs (IsOpenImmersion (b j))
  have (j : C.I₀) : LocallyOfFinitePresentation (p₀ j).left :=
    have : LocallyOfFinitePresentation (p j ≫ b j) := by rw [hp j]; infer_instance
    locallyOfFinitePresentation_of_comp (p j) (b j)
  have : SheafOfModules.IsQuasicoherent (R := X.left.ringCatSheaf) F := isQuasicoherent_scheme F
  have : SheafOfModules.IsFinitePresentation.{u, u, u} (R := X.left.ringCatSheaf) F :=
    isFinitePresentation_scheme F
  exact eventually_isFlatOver_of_charts D c hc i f U₀ V₀ a₀ b₀ p₀ (fun j ↦ by ext; exact hp j)
    C.exists_eq F hflat

end AlgebraicGeometry

end
