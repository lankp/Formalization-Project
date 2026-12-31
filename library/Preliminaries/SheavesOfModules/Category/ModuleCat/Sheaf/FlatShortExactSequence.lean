/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/FlatShortExactSequence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules
public import Mathlib.Algebra.Category.ModuleCat.Stalk
public import Mathlib.CategoryTheory.Sites.LocalSite
public import Mathlib.Topology.Sheaves.Abelian
public import Preliminaries.ModulesOnSites.Colimits
public import Preliminaries.SheavesOnSpaces.Functors.Module.RingedSpace

/-!
# Stalks of short exact sequences of sheaves of modules

## Main definitions

* `DCAG.SheafOfModules.FlatShortExact.abStalk`: the stalk of a sheaf of modules, as an abelian
  group.
* `DCAG.SheafOfModules.FlatShortExact.stalkModule`: the structure of `𝒪_{X, x}`-module on the stalk.
* `DCAG.SheafOfModules.FlatShortExact.stalkLinearMap`: the homomorphism of stalks of a morphism of
  sheaves of modules.

## Main results

* `DCAG.SheafOfModules.FlatShortExact.stalkShortExact`: a short exact sequence of sheaves of modules
  is short exact on stalks.
-/

@[expose] public section

open CategoryTheory TopologicalSpace Limits

namespace DCAG.SheafOfModules.FlatShortExact

universe u

variable {X : AlgebraicGeometry.RingedSpace.{u, u}}

/-- If `F` and `F ⋙ G` preserve the colimit of `K`, then `G` preserves the colimit of `K ⋙ F`. -/
theorem presComp' {C D E : Type*} [Category C] [Category D] [Category E]
    {Jc : Type*} [Category Jc] (K : Jc ⥤ C) (F : C ⥤ D) (G : D ⥤ E)
    [Limits.HasColimit K] (h1 : Limits.PreservesColimit K F)
    (h2 : Limits.PreservesColimit K (F ⋙ G)) :
    Limits.PreservesColimit (K ⋙ F) G :=
  Limits.preservesColimit_of_preserves_colimit_cocone
    (@Limits.isColimitOfPreserves _ _ _ _ _ _ _ F _ (Limits.colimit.isColimit K) h1)
    (@Limits.isColimitOfPreserves _ _ _ _ _ _ _ (F ⋙ G) _ (Limits.colimit.isColimit K) h2)

/-- The functor to sheaves of abelian groups preserves finite colimits. -/
theorem toSheafColim (X : AlgebraicGeometry.RingedSpace.{u, u}) :
    Limits.PreservesFiniteColimits
      (SheafOfModules.toSheaf.{u, u, u, u} (structureSheafRing X)) :=
  have : Limits.PreservesColimits (SheafOfModules.toSheaf.{u, u, u, u} (structureSheafRing X)) :=
    AlgebraicGeometry.SheafOfModules.toSheaf_preservesColimits (structureSheafRing X)
  Limits.PreservesColimitsOfSize.preservesFiniteColimits _

/-- The functor of the stalk on sheaves of abelian groups preserves finite colimits. -/
theorem forgetStalkColim (x : X.carrier) :
    Limits.PreservesFiniteColimits
      (TopCat.Sheaf.forget AddCommGrpCat.{u} X.carrier ⋙
        TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x) := by
  classical
  let : Limits.PreservesColimitsOfSize.{0, 0}
      (TopCat.Sheaf.forget AddCommGrpCat.{u} X.carrier ⋙
        TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x) :=
    (stalkSkyscraperSheafAdjunction x).leftAdjoint_preservesColimits
  exact Limits.PreservesColimitsOfSize.preservesFiniteColimits _

/-- The presheaf of abelian groups of a sheaf of modules. -/
noncomputable def toAbPresheaf (F : SheafOfModules (structureSheafRing X)) :
    TopCat.Presheaf Ab X.carrier :=
  (PresheafOfModules.toPresheaf (structureSheafRing X).obj).obj F.val

/-- The stalk of a sheaf of modules, as an abelian group. -/
noncomputable def abStalk (F : SheafOfModules (structureSheafRing X)) (x : X.carrier) : Ab :=
  (toAbPresheaf F).stalk x

/-- The structure of `𝒪_{X, x}`-module on the stalk. -/
@[reducible] noncomputable def stalkModule (F : SheafOfModules (structureSheafRing X))
    (x : X.carrier) :
    Module (X.presheaf.stalk x) (abStalk F x) := by
  exact PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
    (R := X.presheaf) F.val x

/-- The homomorphism of stalks of a morphism of sheaves of modules. -/
noncomputable def stalkLinearMap {F G : SheafOfModules (structureSheafRing X)} (φ : F ⟶ G)
    (x : X.carrier) :
    letI := stalkModule F x; letI := stalkModule G x;
    (abStalk F x) →ₗ[X.presheaf.stalk x] (abStalk G x) :=
  letI := stalkModule F x; letI := stalkModule G x;
  { toFun := fun s ↦ (ConcreteCategory.hom
      ((TopCat.Presheaf.stalkFunctor Ab x).map
        ((PresheafOfModules.toPresheaf (structureSheafRing X).obj).map φ.val))) s
    map_add' := by intro a b; exact map_add _ _ _
    map_smul' := by
      intro r s
      obtain ⟨U, hU, a, rfl⟩ := TopCat.Presheaf.exists_germ_eq X.presheaf r
      obtain ⟨V, hV, m, rfl⟩ := TopCat.Presheaf.exists_germ_eq (toAbPresheaf F) s
      rw [← TopCat.Presheaf.germ_res_apply X.presheaf (homOfLE inf_le_left) x
          (⟨hU, hV⟩ : x ∈ U ⊓ V),
        ← TopCat.Presheaf.germ_res_apply (toAbPresheaf F) (homOfLE inf_le_right) x
          (⟨hU, hV⟩ : x ∈ U ⊓ V)]
      have nat (t : F.val.obj (Opposite.op (U ⊓ V))) :=
        TopCat.Presheaf.stalkFunctor_map_germ_apply (U ⊓ V) x ⟨hU, hV⟩
          ((PresheafOfModules.toPresheaf (structureSheafRing X).obj).map φ.val) t
      refine (congrArg _ (PresheafOfModules.germ_smul F.val x (U ⊓ V) ⟨hU, hV⟩ _ _).symm).trans
        ((nat _).trans ?_)
      refine (congrArg _ (map_smul (φ.val.app (Opposite.op (U ⊓ V))).hom _ _)).trans ?_
      exact (PresheafOfModules.germ_smul G.val x (U ⊓ V) ⟨hU, hV⟩ _ _).trans
        (congrArg _ (nat _).symm) }

/-- The functor of the stalk from sheaves of modules to abelian groups. -/
noncomputable def stalkF (x : X.carrier) :
    SheafOfModules (structureSheafRing X) ⥤ Ab :=
  SheafOfModules.toSheaf (structureSheafRing X) ⋙
    (TopCat.Sheaf.forget AddCommGrpCat.{u} X.carrier ⋙
      TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x)

/-- The functor of the stalk preserves finite limits. -/
instance preservesFiniteLimits_stalkF (x : X.carrier) :
    PreservesFiniteLimits (stalkF (X := X) x) :=
  let G : Sheaf (Opens.grothendieckTopology X.carrier) AddCommGrpCat.{u} ⥤ Ab :=
    TopCat.Sheaf.forget AddCommGrpCat.{u} X.carrier ⋙
      TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x
  have : PreservesFiniteLimits G :=
    inferInstanceAs (PreservesFiniteLimits (TopCat.Sheaf.forget AddCommGrpCat.{u} X.carrier ⋙
      TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x))
  comp_preservesFiniteLimits (SheafOfModules.toSheaf (structureSheafRing X)) G

/-- The functor of the stalk preserves finite colimits. -/
instance preservesFiniteColimits_stalkF (x : X.carrier) :
    PreservesFiniteColimits (stalkF (X := X) x) :=
  let G : Sheaf (Opens.grothendieckTopology X.carrier) AddCommGrpCat.{u} ⥤ Ab :=
    TopCat.Sheaf.forget AddCommGrpCat.{u} X.carrier ⋙
      TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x
  have : PreservesFiniteColimits G := forgetStalkColim x
  have := toSheafColim X
  comp_preservesFiniteColimits (SheafOfModules.toSheaf (structureSheafRing X)) G

/-- The functor of the stalk preserves zero morphisms. -/
instance preservesZeroMorphisms_stalkF (x : X.carrier) :
    (stalkF (X := X) x).PreservesZeroMorphisms :=
  inferInstance


/-- A short exact sequence of sheaves of modules is short exact on stalks. -/
theorem stalkShortExact
    (S : ShortComplex (SheafOfModules (structureSheafRing X)))
    (hS : S.ShortExact) (x : X.carrier) :
    ∃ (f : letI := stalkModule S.X₁ x; letI := stalkModule S.X₂ x;
          (abStalk S.X₁ x) →ₗ[X.presheaf.stalk x] (abStalk S.X₂ x))
      (g : letI := stalkModule S.X₂ x; letI := stalkModule S.X₃ x;
          (abStalk S.X₂ x) →ₗ[X.presheaf.stalk x] (abStalk S.X₃ x)),
      Function.Injective f ∧ Function.Exact f g ∧ Function.Surjective g := by
  have := hS.map_of_exact (stalkF x)
  exact ⟨stalkLinearMap S.f x, stalkLinearMap S.g x,
    (AddCommGrpCat.mono_iff_injective _).mp this.mono_f,
    (ShortComplex.ab_exact_iff_function_exact _).mp this.exact,
    (AddCommGrpCat.epi_iff_surjective _).mp this.epi_g⟩

end DCAG.SheafOfModules.FlatShortExact
