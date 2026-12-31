/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/MayerVietorisStalkDegeneracies.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.Perfect.MayerVietorisShortExact
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Perfect.ElementaryDistinguishedSquareLiftCounts
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModuleShriekForgetStalk

/-!
# Stalks of the extensions by zero of an elementary distinguished square

Let `(U ⊆ X, V ⟶ X)` be an elementary distinguished square of algebraic spaces with intersection `P
= U ×_X V`, and write `j_!` for the extension by zero along an étale morphism `j`.

## Main results

* `isIso_edsModuleStalk_edsOpen_counit_of_mem`: `j_{U!}(F|_U) ⟶ F` is an isomorphism at the points
  of `U`.
* `isZero_edsModuleStalk_edsOpen_shriek_of_notMem`,
  `isZero_edsModuleStalk_edsInter_shriek_of_notMem`: outside `U` the stalks of the extensions from
  `U` and `P` are zero.
* `isIso_edsModuleStalk_edsEtale_counit_of_notMem`: `j_{V!}(F|_V) ⟶ F` is an isomorphism outside
  `U`.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 03S5, 08GV
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

/-- A module whose underlying abelian group is zero is zero. -/
theorem isZero_of_isZero_forget₂ {R : RingCat.{u}} {M : ModuleCat.{u} R}
    (h : IsZero ((forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u}).obj M)) : IsZero M := by
  rw [IsZero.iff_id_eq_zero]
  refine (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u}).map_injective ?_
  rw [CategoryTheory.Functor.map_id, Functor.map_zero]
  exact h.eq_of_src _ _

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {W : AlgebraicSpaces B S hS} {V : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
  {Uo : Subfunctor W.1} {fV : V ⟶ W.1}
  (hsq : IsElementaryDistinguishedSquare B S hS W.2 Uo fV)
  [HasSheafify (smallEtaleRingedSite B S hS W.1 W.2).J AddCommGrpCat.{u}]
  [(smallEtaleRingedSite B S hS W.1 W.2).J.WEqualsLocallyBijective AddCommGrpCat.{u}]

omit [HasSheafify (smallEtaleRingedSite B S hS W.1 W.2).J AddCommGrpCat.{u}]
  [(smallEtaleRingedSite B S hS W.1 W.2).J.WEqualsLocallyBijective AddCommGrpCat.{u}] in
/-- A map of sheaves of modules is invertible on the stalk at a geometric point as soon as the
underlying map of abelian sheaves is. -/
theorem isIso_edsModuleStalk_of_isIso_sheafFiber
    {M N : Modules.{u, u} B S hS W.1 W.2} (g : M ⟶ N) (x : GeometricPoint B S hS W.1)
    (h : IsIso ((SheafOfModules.toSheaf (structureRingSheaf B S hS W) ⋙
      (etaleSitePoint B S hS W.1 x W.2).sheafFiber).map g)) :
    IsIso ((edsModuleStalk B S hS x).map g) := by
  have := h
  have hnat := (DCAG.sheafModuleFiberCompForget₂ (etaleSitePoint B S hS W.1 x W.2)
    (structureRingSheaf B S hS W)).hom.naturality g
  have hiM : IsIso ((DCAG.sheafModuleFiberCompForget₂ (etaleSitePoint B S hS W.1 x W.2)
      (structureRingSheaf B S hS W)).hom.app M) :=
    Iso.isIso_hom ((DCAG.sheafModuleFiberCompForget₂ (etaleSitePoint B S hS W.1 x W.2)
      (structureRingSheaf B S hS W)).app M)
  have hiN : IsIso ((DCAG.sheafModuleFiberCompForget₂ (etaleSitePoint B S hS W.1 x W.2)
      (structureRingSheaf B S hS W)).hom.app N) :=
    Iso.isIso_hom ((DCAG.sheafModuleFiberCompForget₂ (etaleSitePoint B S hS W.1 x W.2)
      (structureRingSheaf B S hS W)).app N)
  have h2 : IsIso ((edsModuleStalk B S hS x ⋙
        forget₂ (ModuleCat.{u} (((etaleSitePoint B S hS W.1 x W.2).presheafFiber
          (A := RingCat.{u})).obj (structureRingSheaf B S hS W).obj)) AddCommGrpCat.{u}).map g ≫
      (DCAG.sheafModuleFiberCompForget₂ (etaleSitePoint B S hS W.1 x W.2)
        (structureRingSheaf B S hS W)).hom.app N) := by
    rw [hnat]
    infer_instance
  have h3 : IsIso ((edsModuleStalk B S hS x ⋙
      forget₂ (ModuleCat.{u} (((etaleSitePoint B S hS W.1 x W.2).presheafFiber
        (A := RingCat.{u})).obj (structureRingSheaf B S hS W).obj)) AddCommGrpCat.{u}).map g) :=
    IsIso.of_isIso_comp_right _
      ((DCAG.sheafModuleFiberCompForget₂ (etaleSitePoint B S hS W.1 x W.2)
        (structureRingSheaf B S hS W)).hom.app N)
  rw [← isIso_iff_of_reflects_iso ((edsModuleStalk B S hS x).map g)
    (forget₂ (ModuleCat.{u} (((etaleSitePoint B S hS W.1 x W.2).presheafFiber
      (A := RingCat.{u})).obj (structureRingSheaf B S hS W).obj)) AddCommGrpCat.{u})]
  exact h3

omit [HasSheafify (smallEtaleRingedSite B S hS W.1 W.2).J AddCommGrpCat.{u}]
  [(smallEtaleRingedSite B S hS W.1 W.2).J.WEqualsLocallyBijective AddCommGrpCat.{u}] in
/-- A sheaf of modules has vanishing stalk at a geometric point as soon as the underlying abelian
sheaf does. -/
theorem isZero_edsModuleStalk_of_isZero_sheafFiber
    (M : Modules.{u, u} B S hS W.1 W.2) (x : GeometricPoint B S hS W.1)
    (h : IsZero ((etaleSitePoint B S hS W.1 x W.2).sheafFiber.obj
      ((SheafOfModules.toSheaf (structureRingSheaf B S hS W)).obj M))) :
    IsZero ((edsModuleStalk B S hS x).obj M) :=
  isZero_of_isZero_forget₂ (IsZero.of_iso h
    ((DCAG.sheafModuleFiberCompForget₂ (etaleSitePoint B S hS W.1 x W.2)
      (structureRingSheaf B S hS W)).app M))

section Open

variable
  {shriekU : Modules.{u, u} B S hS (edsOpen B S hS hsq).1 (edsOpen B S hS hsq).2 ⥤
    Modules.{u, u} B S hS W.1 W.2}
  (adjU : shriekU ⊣ etaleModulePullback.{u, u} B S hS (edsOpenHom B S hS hsq)
    (isEtale_edsOpenHom B S hS hsq))

/-- The counit of the extension by zero along an étale morphism is an isomorphism on a stalk if that
for abelian sheaves is. -/
private theorem isIso_edsModuleStalk_counit_of_isIso_abelian_counit
    {Y X : AlgebraicSpaces B S hS}
    {shriek : Modules.{u, u} B S hS X.1 X.2 ⥤ Modules.{u, u} B S hS Y.1 Y.2}
    (f : X ⟶ Y) (hf : IsEtale B S hS f.hom) (adj : shriek ⊣ etaleModulePullback.{u, u} B S hS f hf)
    (F : Modules.{u, u} B S hS Y.1 Y.2) (x : GeometricPoint B S hS Y.1)
    (h : IsIso ((etaleSitePoint B S hS Y.1 x Y.2).sheafFiber.map
      ((abelianEtaleExtensionByZeroAdjunction B S hS f hf).counit.app
        ((SheafOfModules.toSheaf (structureRingSheaf B S hS Y)).obj F)))) :
    IsIso ((edsModuleStalk B S hS x).map (adj.counit.app F)) := by
  have h0 : IsIso ((edsModuleStalk B S hS x).map
      ((etaleModuleLowerShriekAdjunction B S hS f hf).counit.app F)) :=
    isIso_edsModuleStalk_of_isIso_sheafFiber B S hS _ x
      (isIso_sheafFiber_toSheaf_etaleModuleCounit B S hS f hf x F h)
  have hu : IsIso ((edsModuleStalk B S hS x).map
      ((Adjunction.leftAdjointUniq adj (etaleModuleLowerShriekAdjunction B S hS f hf)).hom.app
        ((etaleModulePullback.{u, u} B S hS f hf).obj F))) :=
    Iso.isIso_hom ((edsModuleStalk B S hS x).mapIso
      ((Adjunction.leftAdjointUniq adj (etaleModuleLowerShriekAdjunction B S hS f hf)).app
        ((etaleModulePullback.{u, u} B S hS f hf).obj F)))
  rw [(congrArg (edsModuleStalk B S hS x).map
    (Adjunction.leftAdjointUniq_hom_app_counit adj
      (etaleModuleLowerShriekAdjunction B S hS f hf) F)).symm.trans (Functor.map_comp _ _ _)]
  infer_instance

/-- The stalk of an extension by zero along an étale morphism is zero if that for abelian sheaves
is. -/
private theorem isZero_edsModuleStalk_shriek_of_isZero_abelian
    {Y X : AlgebraicSpaces B S hS}
    {shriek : Modules.{u, u} B S hS X.1 X.2 ⥤ Modules.{u, u} B S hS Y.1 Y.2}
    (f : X ⟶ Y) (hf : IsEtale B S hS f.hom) (adj : shriek ⊣ etaleModulePullback.{u, u} B S hS f hf)
    (F : Modules.{u, u} B S hS Y.1 Y.2) (x : GeometricPoint B S hS Y.1)
    (h : IsZero ((etaleSitePoint B S hS Y.1 x Y.2).sheafFiber.obj
      ((abelianEtaleExtensionByZero B S hS f hf).obj
        ((abelianEtaleRestriction B S hS f hf).obj
          ((SheafOfModules.toSheaf (structureRingSheaf B S hS Y)).obj F))))) :
    IsZero ((edsModuleStalk B S hS x).obj
      (shriek.obj ((etaleModulePullback.{u, u} B S hS f hf).obj F))) :=
  IsZero.of_iso
    (isZero_edsModuleStalk_of_isZero_sheafFiber B S hS _ x
      (isZero_sheafFiber_toSheaf_etaleModuleShriek B S hS f hf x
        ((etaleModulePullback.{u, u} B S hS f hf).obj F) h))
    ((edsModuleStalk B S hS x).mapIso
      ((Adjunction.leftAdjointUniq adj (etaleModuleLowerShriekAdjunction B S hS f hf)).app
        ((etaleModulePullback.{u, u} B S hS f hf).obj F)))

omit [HasSheafify (smallEtaleRingedSite B S hS W.1 W.2).J AddCommGrpCat.{u}]
  [(smallEtaleRingedSite B S hS W.1 W.2).J.WEqualsLocallyBijective AddCommGrpCat.{u}] in
/-- The counit of the extension by zero from the open subspace of an elementary distinguished square
is invertible on the stalk at a geometric point of that open subspace. -/
theorem isIso_edsModuleStalk_edsOpen_counit_of_mem
    (F : Modules.{u, u} B S hS W.1 W.2) (x : GeometricPoint B S hS W.1)
    (hx : x.image ∈ Set.range (pointsMap B S hS Uo.toFunctor Uo.ι)) :
    IsIso ((edsModuleStalk B S hS x).map (adjU.counit.app F)) :=
  isIso_edsModuleStalk_counit_of_isIso_abelian_counit B S hS _ _ adjU F x
    (isIso_sheafFiber_edsOpen_counit_of_mem B S hS hsq x
      ((SheafOfModules.toSheaf (structureRingSheaf B S hS W)).obj F) hx)

omit [HasSheafify (smallEtaleRingedSite B S hS W.1 W.2).J AddCommGrpCat.{u}]
  [(smallEtaleRingedSite B S hS W.1 W.2).J.WEqualsLocallyBijective AddCommGrpCat.{u}] in
/-- The extension by zero from the open subspace of an elementary distinguished square has vanishing
stalk at a geometric point outside that open subspace. -/
theorem isZero_edsModuleStalk_edsOpen_shriek_of_notMem
    (adj : shriekU ⊣ etaleModulePullback.{u, u} B S hS (edsOpenHom B S hS hsq)
      (isEtale_edsOpenHom B S hS hsq))
    (F : Modules.{u, u} B S hS W.1 W.2) (x : GeometricPoint B S hS W.1)
    (hx : x.image ∉ Set.range (pointsMap B S hS Uo.toFunctor Uo.ι)) :
    IsZero ((edsModuleStalk B S hS x).obj
      (shriekU.obj ((etaleModulePullback.{u, u} B S hS (edsOpenHom B S hS hsq)
        (isEtale_edsOpenHom B S hS hsq)).obj F))) :=
  isZero_edsModuleStalk_shriek_of_isZero_abelian B S hS _ _ adj F x
    (isZero_sheafFiber_edsOpen_shriek_of_notMem B S hS hsq x
      ((SheafOfModules.toSheaf (structureRingSheaf B S hS W)).obj F) hx)

end Open

section Etale

variable
  {shriekV : Modules.{u, u} B S hS (edsEtale B S hS hsq).1 (edsEtale B S hS hsq).2 ⥤
    Modules.{u, u} B S hS W.1 W.2}
  (adjV : shriekV ⊣ etaleModulePullback.{u, u} B S hS (edsEtaleHom B S hS hsq)
    (isEtale_edsEtaleHom B S hS hsq))

omit [HasSheafify (smallEtaleRingedSite B S hS W.1 W.2).J AddCommGrpCat.{u}]
  [(smallEtaleRingedSite B S hS W.1 W.2).J.WEqualsLocallyBijective AddCommGrpCat.{u}] in
/-- The counit of the extension by zero along the étale morphism of an elementary distinguished
square is invertible on the stalk at a geometric point outside the open subspace. -/
theorem isIso_edsModuleStalk_edsEtale_counit_of_notMem
    (F : Modules.{u, u} B S hS W.1 W.2) (x : GeometricPoint B S hS W.1)
    (hx : x.image ∉ Set.range (pointsMap B S hS Uo.toFunctor Uo.ι)) :
    IsIso ((edsModuleStalk B S hS x).map (adjV.counit.app F)) :=
  isIso_edsModuleStalk_counit_of_isIso_abelian_counit B S hS _ _ adjV F x
    (isIso_sheafFiber_edsEtale_counit_of_notMem B S hS hsq x
      ((SheafOfModules.toSheaf (structureRingSheaf B S hS W)).obj F) hx)

end Etale

section Inter

variable
  {shriekP : Modules.{u, u} B S hS (edsInter B S hS hsq).1 (edsInter B S hS hsq).2 ⥤
    Modules.{u, u} B S hS W.1 W.2}
  (adjP : shriekP ⊣ etaleModulePullback.{u, u} B S hS (edsInterHom B S hS hsq)
    (isEtale_edsInterHom B S hS hsq))

omit [HasSheafify (smallEtaleRingedSite B S hS W.1 W.2).J AddCommGrpCat.{u}]
  [(smallEtaleRingedSite B S hS W.1 W.2).J.WEqualsLocallyBijective AddCommGrpCat.{u}] in
/-- The extension by zero from the intersection of an elementary distinguished square has vanishing
stalk at a geometric point outside the open subspace. -/
theorem isZero_edsModuleStalk_edsInter_shriek_of_notMem
    (adj : shriekP ⊣ etaleModulePullback.{u, u} B S hS (edsInterHom B S hS hsq)
      (isEtale_edsInterHom B S hS hsq))
    (F : Modules.{u, u} B S hS W.1 W.2) (x : GeometricPoint B S hS W.1)
    (hx : x.image ∉ Set.range (pointsMap B S hS Uo.toFunctor Uo.ι)) :
    IsZero ((edsModuleStalk B S hS x).obj
      (shriekP.obj ((etaleModulePullback.{u, u} B S hS (edsInterHom B S hS hsq)
        (isEtale_edsInterHom B S hS hsq)).obj F))) :=
  isZero_edsModuleStalk_shriek_of_isZero_abelian B S hS _ _ adj F x
    (isZero_sheafFiber_edsInter_shriek_of_notMem B S hS hsq x
      ((SheafOfModules.toSheaf (structureRingSheaf B S hS W)).obj F) hx)

end Inter

end AlgebraicGeometry.Space

end
