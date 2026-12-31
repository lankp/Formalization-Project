/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/Acyclicity/PushforwardLargeSource.lean,
StacksFrontier/CategoryTheory/Sites/Cohomology/Acyclicity/PushforwardOfAnInjective.lean,
StacksFrontier/CategoryTheory/Sites/Cohomology/Acyclicity/TotallyAcyclicAnySite.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; the statements on direct images of
three files; one proof for all sites; reduced to the declarations that this library needs;
docstrings.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import Mathlib.CategoryTheory.Sites.Adjunction
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Preliminaries.CohomologyOnSites.Acyclicity.TotallyAcyclicSheaves
public import Preliminaries.CohomologyOnSites.DerivedPushforward.AdditivityOfDirectAndInverseImage
public import Preliminaries.CommutativeAlgebra.MvPolynomial.RegularRing
public import Preliminaries.CommutativeAlgebra.RegularRing.Defs
public import Preliminaries.ModulesOnSites.Sites.Topos.AbelianPushforwardExact
public import Preliminaries.MoreOnAlgebra.Homology.ExtIso
public import Preliminaries.SitesAndSheaves.GlobalSections.ModuleCohomologyComparisonUniverses
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
import Preliminaries.Tags.StacksAttribute

/-!
# The direct image of an injective sheaf of modules is totally acyclic

Let `f : (Sh(C), 𝒪_C) ⟶ (Sh(D), 𝒪_D)` be a morphism of ringed topoi and `I` an injective sheaf of
`𝒪_C`-modules. Then `f_* I` is totally acyclic. For `I` has no higher `Ext` from a torsion-free
abelian sheaf, and the inverse image of a free abelian sheaf is torsion-free.

## Main definitions

* `DCAG.Cohomology.abelianSheafNatIsoOfUnderlying`: an isomorphism of the sheaves of sets of two
  additive functors is an isomorphism of the functors.

## Main results

* `DCAG.Cohomology.ext_eq_zero_of_isTorsionFree_largeSite`: the vanishing of `Ext` for `I`.
* `DCAG.Cohomology.isTotallyAcyclic_pushforwardModules_of_injective_largeSource`: `f_* I` is totally
  acyclic.

## References

* [Stacks Project, Tag 072Z](https://stacks.math.columbia.edu/tag/072Z)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits AlgebraicGeometry
open DCAG.Topos.AbelianPushforward
open DCAG.Sheaves.RingedToposModules (pushforwardModules)
open DCAG.SheafOfModules.Tensor (ringSheaf)

universe m r x v u w v' u' w'

namespace DCAG.Cohomology

/-! ### Torsion-free sheaves and injective sheaves of modules -/

section Tensor

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  [HasSheafify J AddCommGrpCat.{max r m}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{max r m}]
  [HasExt.{x} (Sheaf J AddCommGrpCat.{max r m})]
  [HasInjectiveResolutions (Sheaf J AddCommGrpCat.{max r m})]

omit [J.WEqualsLocallyBijective AddCommGrpCat.{max r m}]
  [HasExt.{x} (Sheaf J AddCommGrpCat.{max r m})]
  [HasInjectiveResolutions (Sheaf J AddCommGrpCat.{max r m})] in
/-- Extension of scalars preserves the injectivity of the first morphism of a short exact sequence
of abelian sheaves with torsion-free quotient. -/
private lemma mono_tensorPresheafMap_of_shortExact
    (R : Cᵒᵖ ⥤ RingCat.{r}) (S : ShortComplex (Sheaf J AddCommGrpCat.{max r m}))
    (hS : S.ShortExact) (hP : ∀ Z, Module.IsTorsionFree ℤ (S.X₃.obj.obj Z)) :
    Mono (ModuleSheafCohomology.Univ.tensorPresheafMap.{m} R S.f.hom) := by
  have := hS.mono_f
  apply PresheafOfModules.mono_of_injective
  intro Z
  have := hP Z
  let E := sheafToPresheaf J AddCommGrpCat.{max r m} ⋙
    (evaluation Cᵒᵖ AddCommGrpCat.{max r m}).obj Z
  exact ModuleSheafCohomology.lTensor_injective_of_exact_of_isTorsionFree
    (S.f.hom.app Z).hom.toIntLinearMap (S.g.hom.app Z).hom.toIntLinearMap
    ((AddCommGrpCat.mono_iff_injective _).mp inferInstance)
    ((ShortComplex.ab_exact_iff_function_exact (S.map E)).mp
      ((Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono E).mp
        inferInstance S hS).1) (R.obj Z)

omit [HasExt.{x} (Sheaf J AddCommGrpCat.{max r m})]
  [HasInjectiveResolutions (Sheaf J AddCommGrpCat.{max r m})] in
/-- A morphism to an injective sheaf of modules extends along the first morphism of a short exact
sequence of abelian sheaves with torsion-free quotient. -/
private lemma exists_extension_of_isTorsionFree
    (R : Sheaf J RingCat.{r}) (I : SheafOfModules.{max r m} R) [Injective I]
    (S : ShortComplex (Sheaf J AddCommGrpCat.{max r m})) (hS : S.ShortExact)
    (hP : ∀ Z, Module.IsTorsionFree ℤ (S.X₃.obj.obj Z))
    (f : S.X₁ ⟶ (SheafOfModules.toSheaf R).obj I) :
    ∃ g : S.X₂ ⟶ (SheafOfModules.toSheaf R).obj I, S.f ≫ g = f := by
  have : Injective I.val := ModuleSheafCohomology.Univ.injective_forget_obj R I
  have := mono_tensorPresheafMap_of_shortExact.{m} J R.obj S hS hP
  obtain ⟨φ, hφ⟩ : ∃ φ, ModuleSheafCohomology.Univ.tensorPresheafMap R.obj S.f.hom ≫ φ =
      ModuleSheafCohomology.Univ.tensorPresheafLift R.obj f.hom :=
    ⟨_, Injective.comp_factorThru _ _⟩
  refine ⟨⟨ModuleSheafCohomology.Univ.tensorPresheafUnit R.obj S.X₂.obj ≫
    (PresheafOfModules.toPresheaf R.obj).map φ⟩, Sheaf.hom_ext ?_⟩
  refine (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ (PresheafOfModules.toPresheaf R.obj).map φ)
      (ModuleSheafCohomology.Univ.tensorPresheafUnit_naturality R.obj S.f.hom)).trans
      ((Category.assoc _ _ _).trans
        ((congrArg (ModuleSheafCohomology.Univ.tensorPresheafUnit R.obj S.X₁.obj ≫ ·) ?_).trans
          (ModuleSheafCohomology.Univ.tensorPresheafUnit_comp_lift R.obj f.hom))))
  exact ((PresheafOfModules.toPresheaf R.obj).map_comp _ _).symm.trans
    (congrArg (PresheafOfModules.toPresheaf R.obj).map hφ)

/-- The groups `Extⁿ` from a torsion-free abelian sheaf to an injective sheaf of modules are zero
for `n > 0`. -/
theorem ext_eq_zero_of_isTorsionFree_largeSite
    (R : Sheaf J RingCat.{r}) (I : SheafOfModules.{max r m} R) [Injective I]
    (T : Sheaf J AddCommGrpCat.{max r m})
    (hT : ∀ Z, Module.IsTorsionFree ℤ (T.obj.obj Z))
    (n : ℕ) (e : Ext.{x} T ((SheafOfModules.toSheaf R).obj I) (n + 1)) : e = 0 :=
  ModuleSheafCohomology.ext_eq_zero_of_resolving
    (fun F : Sheaf J AddCommGrpCat.{max r m} => ∀ Z, Module.IsTorsionFree ℤ (F.obj.obj Z))
    (fun f _ hG => ModuleSheafCohomology.isTorsionFree_of_mono J f hG)
    (ModuleSheafCohomology.exists_isTorsionFree_epi J) ((SheafOfModules.toSheaf R).obj I)
    (ModuleSheafCohomology.ext_one_eq_zero_of_extension _ _
      (exists_extension_of_isTorsionFree.{m} J R I)) n T hT e

end Tensor

/-! ### Torsion-free sheaves and inverse images -/

/-- A morphism from the first term of a short exact sequence to `N` extends to the second term if
`Ext¹` from the third term to `N` is zero. -/
private lemma exists_extension_of_ext_one_eq_zero {A : Type u} [Category.{v} A] [Abelian A]
    [HasExt.{x} A] {S : ShortComplex A} (hS : S.ShortExact) (N : A)
    (h : ∀ e : Ext.{x} S.X₃ N 1, e = 0) (m : S.X₁ ⟶ N) :
    ∃ g : S.X₂ ⟶ N, S.f ≫ g = m := by
  obtain ⟨y, hy⟩ := Ext.contravariant_sequence_exact₁ hS N (Ext.mk₀ m)
    (show 1 + 0 = 1 from rfl) (h _)
  obtain ⟨g, rfl⟩ := (Ext.mk₀_bijective S.X₂ N).2 y
  exact ⟨g, (Ext.mk₀_bijective S.X₁ N).1 (by rwa [← Ext.mk₀_comp_mk₀])⟩

/-- The inverse image of abelian sheaves is additive. -/
private lemma additive_abelianInverseImage {C : Type u} [Category.{v} C] {D : Type u'}
    [Category.{v'} D] {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    (f : MorphismOfTopoi (Sheaf J (Type w)) (Sheaf K (Type w'))) :
    (Sites.abelianInverseImage f).Additive := by
  have : HasZeroObject (Sheaf K AddCommGrpCat.{w'}) := hasZeroObject_of_hasTerminal_object
  have : HasZeroObject (Sheaf J AddCommGrpCat.{w}) := hasZeroObject_of_hasTerminal_object
  have : (Sites.abelianInverseImage f).PreservesZeroMorphisms :=
    Functor.preservesZeroMorphisms_of_preserves_terminal_object
  exact Functor.additive_of_preserves_binary_products _

/-- The inverse image of a torsion-free abelian sheaf is torsion-free. -/
private lemma isTorsionFree_abelianInverseImage {C : Type u} [Category.{v} C] {D : Type u'}
    [Category.{v'} D] {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    (f : MorphismOfTopoi (Sheaf J (Type w)) (Sheaf K (Type w')))
    (F : Sheaf K AddCommGrpCat.{w'})
    (hF : ∀ U, Module.IsTorsionFree ℤ (F.obj.obj U)) (U : Cᵒᵖ) :
    Module.IsTorsionFree ℤ (((Sites.abelianInverseImage f).obj F).obj.obj U) := by
  apply Module.IsTorsionFree.of_smul_eq_zero
  intro n y hy
  by_cases hn : n = 0
  · exact Or.inl hn
  right
  have hmono : Mono (n • 𝟙 F) := by
    have hmono' : Mono (n • 𝟙 F).hom := by
      have (V : Dᵒᵖ) : Mono ((n • 𝟙 F).hom.app V) :=
        (AddCommGrpCat.mono_iff_injective _).2 (IsSMulRegular.of_ne_zero hn)
      exact NatTrans.mono_of_mono_app _
    exact (sheafToPresheaf K AddCommGrpCat.{w'}).mono_of_mono_map hmono'
  have := additive_abelianInverseImage f
  let L := Sites.abelianInverseImage f
  have hm : Mono (((sheafToPresheaf J AddCommGrpCat.{w}).map (L.map (n • 𝟙 F))).app U) :=
    inferInstance
  have hi := (AddCommGrpCat.mono_iff_injective _).mp hm
  rw [Functor.map_zsmul, L.map_id] at hi
  change Function.Injective (fun z : (L.obj F).obj.obj U => n • z) at hi
  apply hi
  simpa only [smul_zero] using hy

/-- The free abelian sheaf on a sheaf of sets is torsion-free. -/
private lemma isTorsionFree_freeAbelianSheaf {C : Type u} [Category.{v} C]
    (J : GrothendieckTopology C) [HasSheafify J AddCommGrpCat.{w}] (K : Sheaf J (Type w))
    (U : Cᵒᵖ) :
    Module.IsTorsionFree ℤ (((Presheaf.freeAbelianSheaf J).obj K.obj).obj.obj U) :=
  ModuleSheafCohomology.isTorsionFree_sheafify J (K.obj ⋙ AddCommGrpCat.free) (fun V ↦ by
    change Module.IsTorsionFree ℤ (FreeAbelianGroup (K.obj.obj V))
    exact Module.Flat.isTorsionFree) U

/-! ### Additive functors to abelian sheaves -/

/-- A natural transformation of the set-valued functors of two additive functors to abelian groups
consists of additive maps. -/
def naturalTransformationAddHom {B : Type u} [Category.{v} B] [Preadditive B]
    [HasBinaryBiproducts B] (F G : B ⥤ AddCommGrpCat.{w}) [F.Additive] [G.Additive]
    (φ : F ⋙ forget AddCommGrpCat ⟶ G ⋙ forget AddCommGrpCat) (X : B) :
    F.obj X →+ G.obj X where
  toFun := φ.app X
  map_zero' := by
    simpa using ConcreteCategory.congr_hom (C := Type w) (φ.naturality (0 : X ⟶ X)) 0
  map_add' a b := by
    let z : F.obj (X ⊞ X) := F.map biprod.inl a + F.map biprod.inr b
    have hf : F.map (biprod.fst : X ⊞ X ⟶ X) z = a := by
      simp [z, ← ConcreteCategory.comp_apply, ← Functor.map_comp]
    have hg : F.map (biprod.snd : X ⊞ X ⟶ X) z = b := by
      simp [z, ← ConcreteCategory.comp_apply, ← Functor.map_comp]
    have hfst := ConcreteCategory.congr_hom (C := Type w)
      (φ.naturality (biprod.fst : X ⊞ X ⟶ X)) z
    have hsnd := ConcreteCategory.congr_hom (C := Type w)
      (φ.naturality (biprod.snd : X ⊞ X ⟶ X)) z
    have hsum := ConcreteCategory.congr_hom (C := Type w)
      (φ.naturality ((biprod.fst : X ⊞ X ⟶ X) + biprod.snd)) z
    change φ.app X (F.map _ z) = G.map _ (φ.app (X ⊞ X) z) at hsum hfst hsnd
    simpa only [Functor.map_add, AddCommGrpCat.hom_add_apply, hf, hg, ← hfst, ← hsnd] using hsum

/-- A natural transformation of the sheaves of sets of two additive functors to abelian sheaves is a
natural transformation of the functors. -/
def abelianSheafNatTransOfUnderlying {B : Type u} [Category.{v} B] [Preadditive B]
    [HasBinaryBiproducts B] {C : Type u'} [Category.{v'} C] (J : GrothendieckTopology C)
    (F G : B ⥤ Sheaf J AddCommGrpCat.{w}) [F.Additive] [G.Additive]
    (φ : F ⋙ sheafCompose J (forget AddCommGrpCat) ⟶
      G ⋙ sheafCompose J (forget AddCommGrpCat)) : F ⟶ G where
  app X := { hom := {
    app U := AddCommGrpCat.ofHom (naturalTransformationAddHom
      (F ⋙ sheafToPresheaf J AddCommGrpCat ⋙ (evaluation _ _).obj U)
      (G ⋙ sheafToPresheaf J AddCommGrpCat ⋙ (evaluation _ _).obj U)
      { app Y := (φ.app Y).hom.app U
        naturality Y Z g := congrArg (fun k ↦ k.hom.app U) (φ.naturality g) } X)
    naturality U V g := by
      ext z
      exact ConcreteCategory.congr_hom (C := Type w) ((φ.app X).hom.naturality g) z } }
  naturality X Y g := by
    ext U z
    exact ConcreteCategory.congr_hom (C := Type w)
      (congrArg (fun k ↦ k.hom.app U) (φ.naturality g)) z

/-- A natural isomorphism of the sheaves of sets of two additive functors to abelian sheaves is a
natural isomorphism of the functors. -/
def abelianSheafNatIsoOfUnderlying {B : Type u} [Category.{v} B] [Preadditive B]
    [HasBinaryBiproducts B] {C : Type u'} [Category.{v'} C] (J : GrothendieckTopology C)
    (F G : B ⥤ Sheaf J AddCommGrpCat.{w}) [F.Additive] [G.Additive]
    (φ : F ⋙ sheafCompose J (forget AddCommGrpCat) ≅
      G ⋙ sheafCompose J (forget AddCommGrpCat)) : F ≅ G where
  hom := abelianSheafNatTransOfUnderlying J F G φ.hom
  inv := abelianSheafNatTransOfUnderlying J G F φ.inv
  hom_inv_id := by
    ext X U z
    exact ConcreteCategory.congr_hom (C := Type w)
      (congrArg (fun k ↦ k.hom.app U) (φ.hom_inv_id_app X)) z
  inv_hom_id := by
    ext X U z
    exact ConcreteCategory.congr_hom (C := Type w)
      (congrArg (fun k ↦ k.hom.app U) (φ.inv_hom_id_app X)) z

/-! ### Direct images -/

section AbelianPushforward

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {D : Type u'} [Category.{v'} D] {K : GrothendieckTopology D}
  (φ : MorphismOfTopoi (Sheaf J (Type w)) (Sheaf K (Type w')))
  [HasSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasInjectiveResolutions (Sheaf J AddCommGrpCat.{w})] [HasSheafify K AddCommGrpCat.{w'}]
  [HasExt.{x} (Sheaf K AddCommGrpCat.{w'})] [HasInjectiveResolutions (Sheaf K AddCommGrpCat.{w'})]
  (R : Sheaf J RingCat.{w}) (I : SheafOfModules.{w} R) [Injective I]

/-- The groups `Extⁿ` from a torsion-free abelian sheaf to the direct image of an injective sheaf of
modules are zero for `n > 0`. -/
theorem ext_eq_zero_abelianPushforward_of_isTorsionFree
    (T : Sheaf K AddCommGrpCat.{w'}) (hT : ∀ U, Module.IsTorsionFree ℤ (T.obj.obj U)) (n : ℕ)
    (a : Ext.{x} T ((abelianPushforward J φ).obj ((SheafOfModules.toSheaf R).obj I)) (n + 1)) :
    a = 0 := by
  have := HasExt.standard (Sheaf J AddCommGrpCat.{w})
  let adj := abelianInverseImageAdjPushforward J φ
  apply ModuleSheafCohomology.ext_eq_zero_of_resolving
    (fun G : Sheaf K AddCommGrpCat.{w'} => ∀ U, Module.IsTorsionFree ℤ (G.obj.obj U))
    ?_ (ModuleSheafCohomology.exists_isTorsionFree_epi K) _ ?_ n T hT a
  · intro G H m _ hH
    exact ModuleSheafCohomology.isTorsionFree_of_mono K m hH
  · apply ModuleSheafCohomology.ext_one_eq_zero_of_extension
    intro S hS hP m
    obtain ⟨g, hg⟩ := exists_extension_of_ext_one_eq_zero
      (ShortComplex.ShortExact.map_of_exact hS (Sites.abelianInverseImage φ)) _
      (fun e => ext_eq_zero_of_isTorsionFree_largeSite.{w} J R I _
        (isTorsionFree_abelianInverseImage φ S.X₃ hP) 0 e)
      ((adj.homEquiv _ _).symm m)
    have hg' : (Sites.abelianInverseImage φ).map S.f ≫ g = (adj.homEquiv _ _).symm m := hg
    exact ⟨adj.homEquiv _ _ g, by
      rw [← adj.homEquiv_naturality_left, hg', Equiv.apply_symm_apply]⟩

/-- The direct image of the abelian sheaf of an injective sheaf of modules is totally acyclic, for
every morphism of topoi. -/
theorem isTotallyAcyclic_abelianPushforward_of_injective :
    IsTotallyAcyclic K ((abelianPushforward J φ).obj ((SheafOfModules.toSheaf R).obj I)) := by
  intro T p hp
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hp)
  exact subsingleton_of_forall_eq 0 (ext_eq_zero_abelianPushforward_of_isTorsionFree φ R I _
    (isTorsionFree_freeAbelianSheaf K T) n)

end AbelianPushforward

section Modules

variable {X : RingedTopos.{v, u, w}} {Y : RingedTopos.{v', u', w'}}
  [X.J.HasSheafCompose (forget RingCat.{w})] [Y.J.HasSheafCompose (forget RingCat.{w'})]
  [X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{w'} RingCat.{w'})]
  [X.J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [Y.J.HasSheafCompose (forget AddCommGrpCat.{w'})]
  (f : DCAG.Sheaves.RingedToposModules.RingedToposHom X Y)

variable [HasSheafify Y.J AddCommGrpCat.{w'}] [HasExt.{x} (Sheaf Y.J AddCommGrpCat.{w'})]
  [HasInjectiveResolutions (Sheaf Y.J AddCommGrpCat.{w'})]
  [HasSheafify X.J AddCommGrpCat.{w}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasInjectiveResolutions (Sheaf X.J AddCommGrpCat.{w})]
  (I : SheafOfModules.{w} (ringSheaf X.O)) [hI : Injective I]

/-- The abelian sheaf of a direct image of modules is the direct image of the abelian sheaf. -/
def pushforwardModulesAbelianIsoLargeSource :
    pushforwardModules f ⋙ SheafOfModules.toSheaf (ringSheaf Y.O) ≅
      SheafOfModules.toSheaf (ringSheaf (X : RingedTopos.{v, u, w}).O) ⋙
        abelianPushforward X.J f.toToposHom := by
  have : HasBinaryBiproducts (SheafOfModules.{w} (ringSheaf X.O)) :=
    HasBinaryBiproducts.of_hasBinaryProducts
  have : HasZeroObject (Sheaf Y.J AddCommGrpCat.{w'}) := hasZeroObject_of_hasTerminal_object
  have : HasZeroObject (Sheaf X.J AddCommGrpCat.{w}) := hasZeroObject_of_hasTerminal_object
  have : (Sites.abelianInverseImage f.toToposHom).PreservesZeroMorphisms :=
    Functor.preservesZeroMorphisms_of_preserves_terminal_object
  have : (Sites.abelianInverseImage f.toToposHom).Additive :=
    Functor.additive_of_preserves_binary_products _
  have : (abelianPushforward X.J f.toToposHom).Additive :=
    (abelianInverseImageAdjPushforward X.J f.toToposHom).right_adjoint_additive
  exact abelianSheafNatIsoOfUnderlying Y.J _ _ (Iso.refl _)

omit [Y.J.HasSheafCompose (forget AddCommGrpCat.{w'})] in
/-- **Tag 072Z.** The abelian sheaf of the direct image of an injective sheaf of modules under a
morphism of ringed topoi is totally acyclic. -/
@[stacks 072Z "the source ringed topos's object, morphism and section universes unrelated"]
theorem isTotallyAcyclic_pushforwardModules_of_injective_largeSource :
    IsTotallyAcyclic Y.J
      ((SheafOfModules.toSheaf (ringSheaf Y.O)).obj ((pushforwardModules f).obj I)) := fun K p hp ↦
  (((extFunctorObj.{x} ((Presheaf.freeAbelianSheaf Y.J).obj K.obj) p).mapIso
      ((pushforwardModulesAbelianIsoLargeSource f).app I)).addCommGroupIsoToAddEquiv).toEquiv
        |>.subsingleton_congr.2
    (isTotallyAcyclic_abelianPushforward_of_injective.{x} f.toToposHom (ringSheaf X.O) I K p hp)

end Modules

section SheafCohomology

variable {X : RingedTopos.{v, u, w}} {Y : RingedTopos.{w', u', w'}}
  [X.J.HasSheafCompose (forget RingCat.{w})] [Y.J.HasSheafCompose (forget RingCat.{w'})]
  [X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{w'} RingCat.{w'})]
  [X.J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [Y.J.HasSheafCompose (forget AddCommGrpCat.{w'})]
  (f : DCAG.Sheaves.RingedToposModules.RingedToposHom X Y)
  [HasSheafify Y.J AddCommGrpCat.{w'}] [HasExt.{x} (Sheaf Y.J AddCommGrpCat.{w'})]
  [HasInjectiveResolutions (Sheaf Y.J AddCommGrpCat.{w'})]
  [HasSheafify X.J AddCommGrpCat.{w}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasInjectiveResolutions (Sheaf X.J AddCommGrpCat.{w})]
  [HasSheafify Y.J (Type w')]
  (I : SheafOfModules.{w} (ringSheaf X.O)) [hI : Injective I]

omit [Y.J.HasSheafCompose (forget AddCommGrpCat.{w'})] in
/-- The cohomology of the direct image of an injective sheaf of modules over an object of the site
is zero in positive degrees. -/
theorem isZero_sheafH'_pushforwardModules_of_injective (V : Y.C) (p : ℕ) (hp : 0 < p) :
    IsZero (Sheaf.H'.{x, w', u'} ((SheafOfModules.toSheaf (ringSheaf Y.O)).obj
      ((pushforwardModules f).obj I)) p V) := by
  have := Presheaf.isIso_freeAbelianSheaf_map_of_W Y.J
    (toSheafify Y.J (yoneda.obj V)) (Y.J.W_toSheafify _)
  have h := isTotallyAcyclic_pushforwardModules_of_injective_largeSource.{x} f I
    ((presheafToSheaf Y.J (Type w')).obj (yoneda.obj V)) p hp
  refine IsZero.of_iso ?_ (((extFunctor.{x} p).mapIso (asIso ((Presheaf.freeAbelianSheaf Y.J).map
    (toSheafify Y.J (yoneda.obj V)))).symm.op).app _)
  exact AddCommGrpCat.isZero_iff_subsingleton.2 h

end SheafCohomology

end DCAG.Cohomology

end
