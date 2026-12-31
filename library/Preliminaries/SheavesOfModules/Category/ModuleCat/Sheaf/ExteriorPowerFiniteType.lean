/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/ExteriorPowerFiniteType.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.AffineBaseChange.Basic
public import Preliminaries.ModulesOnSites.Topologies.ModuleTypesOnSite
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.QuasicoherentAlgebras
public import Preliminaries.SheavesOfModules.DeRham.Complex.DifferentialForms
public import SchemeTheory.CohomologyOfSchemes.CoherenceCriteria.Basic

/-!
# Finiteness of the exterior powers of a sheaf of modules

## Main results

* `DCAG.SheafOfModules.exists_isFinite_presentation_exteriorPower`: the exterior powers of a module
  with a finite presentation have one.
* `DCAG.SheafOfModules.exists_isFinite_presentation_exteriorPower_over`: the exterior powers of a
  module with a finite presentation over an open set have one over this set.
* `DCAG.SheafOfModules.isFinitePresentation_exteriorPower`: the exterior powers of a module of
  finite presentation are of finite presentation.
* `DCAG.SheafOfModules.isFiniteType_exteriorPower`: the exterior powers of a module of finite
  presentation are of finite type.
* `DCAG.SheafOfModules.isFiniteType_exteriorPower_of_isCoherent`: the exterior powers of a coherent
  module are of finite type.
* `AlgebraicGeometry.Scheme.Modules.isFinitePresentation_exteriorPower`: **Each exterior power of a
  sheaf of modules of finite presentation on a scheme is of finite presentation.**.
* `AlgebraicGeometry.Scheme.Modules.isFiniteType_exteriorPower`: **Each exterior power of a sheaf of
  modules of finite presentation on a scheme is of finite type.**.
* `AlgebraicGeometry.Scheme.Modules.isFiniteType_exteriorPower_of_isCoherent`: **Each exterior power
  of a coherent sheaf of modules on a scheme is of finite type.** This is the finiteness input of
  Tag 0B3T; its quasi-coherent companion is `DCAG.SheafOfModules.isQuasicoherent_exteriorPower`.
* `AlgebraicGeometry.Scheme.Modules.isQuasicoherent_exteriorPower`: the exterior powers of a
  quasi-coherent module are quasi-coherent.
* `AlgebraicGeometry.Scheme.Modules.isQuasicoherent_exteriorPower_of_isCoherent`: the exterior
  powers of a coherent module on a scheme are quasi-coherent.
* `AlgebraicGeometry.Scheme.Modules.isCoherent_exteriorPower`: the exterior powers of a coherent
  module on a locally Noetherian scheme are coherent.

## References

* [Stacks Project, Tag 01CK](https://stacks.math.columbia.edu/tag/01CK)
* [Stacks Project, Tag 01XZ](https://stacks.math.columbia.edu/tag/01XZ)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

universe v₁ v₂ u₁ u₂ u

namespace DCAG.SheafOfModules

attribute [local implicit_reducible] TopCat.Sheaf TopCat.Presheaf.IsSheaf
  AlgebraicGeometry.SheafedSpace.sheaf

/-! ### Finiteness of the four presentation constructions -/

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}
  [HasSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- The presentation of a cokernel of a morphism of finite free modules is finite. -/
instance presentationOfIsCokernelFree_isFinite {ι σ : Type u} [Finite ι] [Finite σ]
    {M : _root_.SheafOfModules.{u} R}
    (f : _root_.SheafOfModules.free (R := R) ι ⟶ _root_.SheafOfModules.free σ)
    (g : _root_.SheafOfModules.free (R := R) σ ⟶ M) (H : f ≫ g = 0)
    (H' : IsColimit (CokernelCofork.ofπ g H)) :
    (_root_.SheafOfModules.presentationOfIsCokernelFree f g H H').IsFinite where
  isFiniteType_generators := ⟨inferInstanceAs (Finite σ)⟩
  isFiniteType_relations := ⟨inferInstanceAs (Finite ι)⟩

/-- A finite presentation remains so along an isomorphism. -/
instance presentationOfIso_isFinite {M N : _root_.SheafOfModules.{u} R} (e : M ≅ N)
    (P : M.Presentation) [hP : P.IsFinite] : (presentationOfIso e P).IsFinite :=
  inferInstanceAs (_root_.SheafOfModules.Presentation.IsFinite
    (_root_.SheafOfModules.Presentation.ofIsIso e.hom P))

/-- The presentation of a finite free module is finite. -/
instance presentationFree_isFinite (σ : Type u) [Finite σ] :
    (presentationFree (R := R) σ).IsFinite :=
  inferInstanceAs (_root_.SheafOfModules.Presentation.IsFinite
    (_root_.SheafOfModules.presentationOfIsCokernelFree (ι := PEmpty.{u + 1}) 0 (𝟙 _) (by simp)
      isColimitCokernelCoforkId))

/-- The presentation of the structure sheaf is finite. -/
instance presentationUnit_isFinite : (presentationUnit (R := R)).IsFinite where
  isFiniteType_generators := ⟨inferInstanceAs (Finite PUnit.{u + 1})⟩
  isFiniteType_relations := ⟨inferInstanceAs (Finite PEmpty.{u + 1})⟩

section OpenSubspace

variable {X : RingedSpace.{u, u}} (U : Opens X.carrier)

/-- A finite presentation on the open subspace `U` is one over `U`. -/
instance presentationOfOpenSubspaceIso_isFinite
    {M : _root_.SheafOfModules.{u} ((structureSheafRing X).over U)}
    {N : _root_.SheafOfModules.{u}
      (structureSheafRing (openSubspace U))}
    (e : (openSubspaceEquiv U).functor.obj M ≅ N) (P : N.Presentation) [hP : P.IsFinite] :
    (presentationOfOpenSubspaceIso U e P).IsFinite :=
  presentationOfIso_isFinite _ _
    (hP := _root_.SheafOfModules.Presentation.IsFinite.map P (openSubspaceEquiv U).inverse
      (U.sheafOfModulesEquivOverInverseUnit (structureSheafRing X)).symm)

end OpenSubspace

/-! ### Finite presentations of the exterior powers -/

/-- The exterior powers of a module with a finite presentation have one. -/
theorem exists_isFinite_presentation_exteriorPower {Y : RingedSpace.{u, u}}
    {M : _root_.SheafOfModules.{u} (structureSheafRing Y)}
    (q : M.Presentation) [hq : q.IsFinite]
    (A : _root_.SheafOfModules.TensorExteriorSymmetricAlgebras
      (Opens.grothendieckTopology Y.carrier) M) (n : ℕ) :
    ∃ p : (A.exteriorPower n).Presentation, p.IsFinite := by
  let _ : HasSheafify (Opens.grothendieckTopology Y.carrier) AddCommGrpCat.{u} := inferInstance
  let _ : (Opens.grothendieckTopology Y.carrier).WEqualsLocallyBijective AddCommGrpCat.{u} :=
    inferInstance
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨presentationOfIso A.exteriorPieceZeroIsoUnit.symm presentationUnit, inferInstance⟩
  · obtain ⟨T, ιJ, ιK, hJ, hK, -, -, hT₃, hex, hepi, ⟨e₁⟩, ⟨e₂⟩⟩ :=
      exists_free_exteriorPower_presentation
        (S := ShortComplex.mk q.relationsHom q.generators.π q.relationsHom_comp_π)
        (ShortComplex.exact_of_g_is_cokernel _ q.isColimitRelationsHom) q.generators.epi
        (_root_.SheafOfModules.ringedSpaceAlgebras Y _) A
        q.relations.I q.generators.I (Iso.refl _) (Iso.refl _) n hn
    have := hepi
    have : Finite ιJ := hJ inferInstance inferInstance
    have : Finite ιK := hK inferInstance
    rw [← hT₃]
    exact ⟨_root_.SheafOfModules.presentationOfIsCokernelFree
      (e₁.inv ≫ T.f ≫ e₂.hom) (e₂.inv ≫ T.g) (by simp [T.zero])
      (IsCokernel.ofIso _ hex.gIsCokernel _ e₁ e₂ (Iso.refl _) (by simp) (by simp)),
      inferInstance⟩

section Over

variable {X : RingedSpace.{u, u}} (U : Opens X.carrier)
  (F : _root_.SheafOfModules.{u} (structureSheafRing X))
  (A : _root_.SheafOfModules.TensorExteriorSymmetricAlgebras
    (Opens.grothendieckTopology X.carrier) F)

/-- The exterior powers of a module with a finite presentation over an open set have one over this
set. -/
theorem exists_isFinite_presentation_exteriorPower_over
    (p : (F.over U).Presentation) [hp : p.IsFinite] (n : ℕ) :
    ∃ r : ((A.exteriorPower n).over U).Presentation, r.IsFinite := by
  have hB := _root_.SheafOfModules.isExteriorAlgebra_sectionwiseExteriorAlgebra_val
    (J := (Opens.grothendieckTopology X.carrier).over U) (Osharp := X.sheaf.over U) (F.over U)
  let η := (U.sheafOfModulesEquivOverUnit (structureSheafRing X)).symm
  obtain ⟨q, hq⟩ := exists_isFinite_presentation_exteriorPower
    (p.map (openSubspaceEquiv U).functor η) (openSubspaceAlgebras U F) n
    (hq := _root_.SheafOfModules.Presentation.IsFinite.map p (openSubspaceEquiv U).functor η)
  exact ⟨presentationOfIso
    (exteriorPowerOverIso F U n A.exterior A.exteriorGenerator
      A.exterior_isExteriorAlgebra _ _ hB).symm
    (presentationOfOpenSubspaceIso U (exteriorPowerPushforwardIso
      (Opens.grothendieckTopology ↥U) (openSubspaceSiteFunctor U)
      (Jt := (Opens.grothendieckTopology X.carrier).over U) (Osharp := X.sheaf.over U)
      (F.over U) n _ _ hB (openSubspaceAlgebras U F).exterior
      (openSubspaceAlgebras U F).exteriorGenerator
      (openSubspaceAlgebras U F).exterior_isExteriorAlgebra) q),
    presentationOfIso_isFinite _ _
      (hP := presentationOfOpenSubspaceIso_isFinite U _ q (hP := hq))⟩

end Over

/-! ### The conclusions on a ringed space -/

section Conclusions

variable {X : RingedSpace.{u, u}}
  (F : _root_.SheafOfModules.{u} (structureSheafRing X))
  (A : _root_.SheafOfModules.TensorExteriorSymmetricAlgebras
    (Opens.grothendieckTopology X.carrier) F)

/-- The exterior powers of a module of finite presentation are of finite presentation. -/
@[stacks 01CK "exterior powers of a module of finite presentation"]
theorem isFinitePresentation_exteriorPower [F.IsFinitePresentation] (n : ℕ) :
    (A.exteriorPower n).IsFinitePresentation := by
  obtain ⟨c, hc⟩ :=
    _root_.SheafOfModules.IsFinitePresentation.exists_quasicoherentData.{u, u, u} F
  choose r hr using fun i ↦
    exists_isFinite_presentation_exteriorPower_over (c.X i) F A (c.presentation i) n
      (hp := hc.isFinite_presentation i)
  exact ⟨{ I := c.I, X := c.X, coversTop := c.coversTop, presentation := r }, ⟨hr⟩⟩

/-- The exterior powers of a module of finite presentation are of finite type. -/
theorem isFiniteType_exteriorPower [F.IsFinitePresentation] (n : ℕ) :
    (A.exteriorPower n).IsFiniteType :=
  have := isFinitePresentation_exteriorPower F A n
  inferInstance

/-- The exterior powers of a coherent module are of finite type. -/
theorem isFiniteType_exteriorPower_of_isCoherent [F.IsCoherent] (n : ℕ) :
    (A.exteriorPower n).IsFiniteType :=
  have := _root_.SheafOfModules.isFinitePresentation_of_isCoherent F
  isFiniteType_exteriorPower F A n

end Conclusions

end DCAG.SheafOfModules

/-! ### The scheme-level statements -/

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} (F : X.Modules)

/-- **Each exterior power of a sheaf of modules of finite presentation on a scheme is of finite
presentation.** -/
instance isFinitePresentation_exteriorPower [hF : F.IsFinitePresentation] (n : ℕ) :
    (Scheme.Modules.exteriorPower F (n : ℤ)).IsFinitePresentation :=
  have : _root_.SheafOfModules.IsFinitePresentation.{u, u, u}
    (R := structureSheafRing X.toRingedSpace) F := hF
  DCAG.SheafOfModules.isFinitePresentation_exteriorPower (X := X.toRingedSpace) F
    (_root_.SheafOfModules.algebras _ F) n

/-- **Each exterior power of a sheaf of modules of finite presentation on a scheme is of finite
type.** -/
instance isFiniteType_exteriorPower [hF : F.IsFinitePresentation] (n : ℕ) :
    _root_.SheafOfModules.IsFiniteType.{u, u, u} (Scheme.Modules.exteriorPower F (n : ℤ)) :=
  have : _root_.SheafOfModules.IsFinitePresentation.{u, u, u}
    (R := structureSheafRing X.toRingedSpace) F := hF
  DCAG.SheafOfModules.isFiniteType_exteriorPower (X := X.toRingedSpace) F
    (_root_.SheafOfModules.algebras _ F) n

/-- **Each exterior power of a coherent sheaf of modules on a scheme is of finite type.** This is
the finiteness input of Tag 0B3T; its quasi-coherent companion is
`DCAG.SheafOfModules.isQuasicoherent_exteriorPower`. -/
instance isFiniteType_exteriorPower_of_isCoherent [hF : F.IsCoherent] (n : ℕ) :
    _root_.SheafOfModules.IsFiniteType.{u, u, u} (Scheme.Modules.exteriorPower F (n : ℤ)) :=
  have : _root_.SheafOfModules.IsCoherent
    (R := structureSheafRing X.toRingedSpace) F := hF
  DCAG.SheafOfModules.isFiniteType_exteriorPower_of_isCoherent (X := X.toRingedSpace) F
    (_root_.SheafOfModules.algebras _ F) n

/-- The exterior powers of a quasi-coherent module are quasi-coherent. -/
instance isQuasicoherent_exteriorPower [hF : F.IsQuasicoherent] (n : ℕ) :
    _root_.SheafOfModules.IsQuasicoherent.{u, u, u} (Scheme.Modules.exteriorPower F (n : ℤ)) :=
  have : _root_.SheafOfModules.IsQuasicoherent.{u, u, u}
    (R := structureSheafRing X.toRingedSpace) F := hF
  DCAG.SheafOfModules.isQuasicoherent_exteriorPower (X := X.toRingedSpace) F
    (_root_.SheafOfModules.algebras _ F) n

/-- The exterior powers of a coherent module on a scheme are quasi-coherent. -/
instance isQuasicoherent_exteriorPower_of_isCoherent [hF : F.IsCoherent] (n : ℕ) :
    _root_.SheafOfModules.IsQuasicoherent.{u, u, u} (Scheme.Modules.exteriorPower F (n : ℤ)) :=
  have _hFr : _root_.SheafOfModules.IsCoherent
    (R := structureSheafRing X.toRingedSpace) F := hF
  have : _root_.SheafOfModules.IsQuasicoherent.{u, u, u}
    (R := structureSheafRing X.toRingedSpace) F :=
    _root_.SheafOfModules.isQuasicoherent_of_isCoherent F
  DCAG.SheafOfModules.isQuasicoherent_exteriorPower (X := X.toRingedSpace) F
    (_root_.SheafOfModules.algebras _ F) n

/-- The exterior powers of a coherent module on a locally Noetherian scheme are coherent. -/
instance isCoherent_exteriorPower [IsLocallyNoetherian X] [hF : F.IsCoherent] (n : ℕ) :
    _root_.SheafOfModules.IsCoherent (Scheme.Modules.exteriorPower F (n : ℤ)) :=
  have _hFr : _root_.SheafOfModules.IsCoherent
    (R := structureSheafRing X.toRingedSpace) F := hF
  have : _root_.SheafOfModules.IsQuasicoherent.{u, u, u}
    (R := structureSheafRing X.toRingedSpace) F :=
    _root_.SheafOfModules.isQuasicoherent_of_isCoherent F
  have : _root_.SheafOfModules.IsQuasicoherent.{u, u, u}
      (Scheme.Modules.exteriorPower F (n : ℤ)) :=
    DCAG.SheafOfModules.isQuasicoherent_exteriorPower (X := X.toRingedSpace) F
      (_root_.SheafOfModules.algebras _ F) n
  have : _root_.SheafOfModules.IsFiniteType.{u, u, u}
      (Scheme.Modules.exteriorPower F (n : ℤ)) :=
    DCAG.SheafOfModules.isFiniteType_exteriorPower_of_isCoherent (X := X.toRingedSpace) F
      (_root_.SheafOfModules.algebras _ F) n
  DCAG.AlgebraicGeometry.CoherenceCriteria.isCoherent_of_isQuasicoherent_of_isFiniteType
    (Scheme.Modules.exteriorPower F (n : ℤ))

end AlgebraicGeometry.Scheme.Modules

end
