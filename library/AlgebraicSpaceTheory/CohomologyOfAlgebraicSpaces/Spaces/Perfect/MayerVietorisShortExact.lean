/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/MayerVietorisShortExact.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModuleShriekForgetStalk
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleAbelianExtensionByZeroStalk
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Perfect.MayerVietorisComparison
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModuleExtensionByZeroForget
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModuleStalkConservative
public import Preliminaries.HomologicalAlgebra.Spaces.Perfect.MayerVietorisSplittingMap
public import Preliminaries.ModulesOnSites.Sheaf.SitePointStalkAdditive
public import Preliminaries.ModulesOnSites.Sheaf.SitePointStalkAcyclic

/-!
# The Mayer–Vietoris sequence from its stalks

Let `(U ⊆ X, V ⟶ X)` be an elementary distinguished square of algebraic spaces with intersection `P
= U ×_X V`, and write `j_!` for the extension by zero along an étale morphism `j`.

## Main definitions

* `edsModuleStalk`: the stalk of a module at a geometric point of `X`.

## Main results

* `shortExact_edsShriekMayerVietoris_of_stalks`: the sequence is exact if at every geometric point
  of `U` the morphisms from `P` to `V` and from `U` to `X` are isomorphisms, and at every other one
  the terms of `U` and `P` are zero and the morphism from `V` to `X` is an isomorphism.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tag 08GV
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {W : AlgebraicSpaces B S hS} {V : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
  {Uo : Subfunctor W.1} {fV : V ⟶ W.1}
  (hsq : IsElementaryDistinguishedSquare B S hS W.2 Uo fV)
  [HasSheafify (smallEtaleRingedSite B S hS W.1 W.2).J AddCommGrpCat.{u}]
  [(smallEtaleRingedSite B S hS W.1 W.2).J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  {shriekU : Modules.{u, u} B S hS (edsOpen B S hS hsq).1 (edsOpen B S hS hsq).2 ⥤
    Modules.{u, u} B S hS W.1 W.2}
  {shriekV : Modules.{u, u} B S hS (edsEtale B S hS hsq).1 (edsEtale B S hS hsq).2 ⥤
    Modules.{u, u} B S hS W.1 W.2}
  {shriekP : Modules.{u, u} B S hS (edsInter B S hS hsq).1 (edsInter B S hS hsq).2 ⥤
    Modules.{u, u} B S hS W.1 W.2}
  (adjU : shriekU ⊣ etaleModulePullback.{u, u} B S hS (edsOpenHom B S hS hsq)
    (isEtale_edsOpenHom B S hS hsq))
  (adjV : shriekV ⊣ etaleModulePullback.{u, u} B S hS (edsEtaleHom B S hS hsq)
    (isEtale_edsEtaleHom B S hS hsq))
  (adjP : shriekP ⊣ etaleModulePullback.{u, u} B S hS (edsInterHom B S hS hsq)
    (isEtale_edsInterHom B S hS hsq))

/-- The stalk at a geometric point, as a functor on the modules on the ambient space of an
elementary distinguished square. -/
abbrev edsModuleStalk (x : GeometricPoint B S hS W.1) :=
  geometricModuleStalkFunctor B S hS W.1 W.2 (structureRingSheaf B S hS W) x

/-- The Mayer–Vietoris sequence of an elementary distinguished square is exact if its morphisms and
terms have the expected stalks at the geometric points inside and outside the open subspace. -/
theorem shortExact_edsShriekMayerVietoris_of_stalks
    (F : Modules.{u, u} B S hS W.1 W.2)
    (hbU : ∀ x : GeometricPoint B S hS W.1,
      x.image ∈ Set.range (pointsMap B S hS Uo.toFunctor Uo.ι) →
      IsIso ((edsModuleStalk B S hS x).map
        ((edsShriekEtaleComparison B S hS hsq adjV adjP).app F)))
    (hgU : ∀ x : GeometricPoint B S hS W.1,
      x.image ∈ Set.range (pointsMap B S hS Uo.toFunctor Uo.ι) →
      IsIso ((edsModuleStalk B S hS x).map (adjU.counit.app F)))
    (hPzero : ∀ x : GeometricPoint B S hS W.1,
      x.image ∉ Set.range (pointsMap B S hS Uo.toFunctor Uo.ι) →
      IsZero ((edsModuleStalk B S hS x).obj
        (shriekP.obj ((etaleModulePullback.{u, u} B S hS (edsInterHom B S hS hsq)
          (isEtale_edsInterHom B S hS hsq)).obj F))))
    (hUzero : ∀ x : GeometricPoint B S hS W.1,
      x.image ∉ Set.range (pointsMap B S hS Uo.toFunctor Uo.ι) →
      IsZero ((edsModuleStalk B S hS x).obj
        (shriekU.obj ((etaleModulePullback.{u, u} B S hS (edsOpenHom B S hS hsq)
          (isEtale_edsOpenHom B S hS hsq)).obj F))))
    (hdV : ∀ x : GeometricPoint B S hS W.1,
      x.image ∉ Set.range (pointsMap B S hS Uo.toFunctor Uo.ι) →
      IsIso ((edsModuleStalk B S hS x).map (adjV.counit.app F))) :
    (ShortComplex.mayerVietoris
      ((edsShriekOpenComparison B S hS hsq adjU adjP).app F)
      ((edsShriekEtaleComparison B S hS hsq adjV adjP).app F)
      (adjU.counit.app F) (adjV.counit.app F)
      (zero_edsShriekMayerVietoris B S hS hsq adjU adjV adjP F)).ShortExact := by
  classical
  have key : ∀ x : GeometricPoint B S hS W.1, ((edsModuleStalk B S hS x).mapShortComplex.obj
      (ShortComplex.mayerVietoris
      ((edsShriekOpenComparison B S hS hsq adjU adjP).app F)
      ((edsShriekEtaleComparison B S hS hsq adjV adjP).app F)
      (adjU.counit.app F) (adjV.counit.app F)
      (zero_edsShriekMayerVietoris B S hS hsq adjU adjV adjP F))).ShortExact := by
    intro x
    by_cases hx : x.image ∈ Set.range (pointsMap B S hS Uo.toFunctor Uo.ι)
    · exact ShortComplex.shortExact_map_of_isIso _ _ _ _ _ _ (hbU x hx) (hgU x hx)
    · exact ShortComplex.shortExact_map_of_isZero _ _ _ _ _ _ (hPzero x hx) (hUzero x hx)
        (hdV x hx)
  refine { exact := ?_, mono_f := ?_, epi_g := ?_ }
  · refine (DCAG.exact_iff_forall_exact_map_sheafModuleFiber
      (structureRingSheaf B S hS W)
      (isConservativeFamilyOfPoints_etaleSitePoint B S hS W.1 W.2) _).2 ?_
    rintro ⟨Φ, hΦ⟩
    obtain ⟨x, rfl⟩ := (ObjectProperty.ofObj_iff _ Φ).1 hΦ
    exact (key x).exact
  · exact mono_of_mono_geometricModuleStalk B S hS W.1 W.2 (structureRingSheaf B S hS W) _
      fun x ↦ (key x).mono_f
  · exact epi_of_epi_geometricModuleStalk B S hS W.1 W.2 (structureRingSheaf B S hS W) _
      fun x ↦ (key x).epi_g

end AlgebraicGeometry.Space

end
