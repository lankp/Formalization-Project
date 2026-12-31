/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/QcohOverAlgebra/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.SitesAndSheaves.SmallSiteSheafification
public import Preliminaries.ModulesOnSites.Sheaf.RestrictScalarsFullyFaithful
public import Preliminaries.ModulesOnSites.Differentials
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.ConstructionsOfSchemes.QcohOverAlgebra.RestrictScalars
public import SchemeTheory.MorphismsOfSchemes.AffineQcohPushforward.Basic

/-!
# Quasi-coherent modules over a quasi-coherent algebra

Let `S` be a scheme and `A` a sheaf of `𝒪_S`-algebras that is quasi-coherent as an `𝒪_S`-module. A
quasi-coherent `A`-module is quasi-coherent as an `𝒪_S`-module.

## Main results

* `DCAG.AlgebraicGeometry.QcohOverAlgebra.isQuasicoherent_restrictScalars`: the statement for `A`.
* `DCAG.AlgebraicGeometry.QcohOverAlgebra.isQuasicoherent_restrictScalars_pushforwardModules`: the
  case `A = f_* 𝒪_X` of an affine morphism `f : X ⟶ S`.

## References

* [Stacks Project, Tag 0H88](https://stacks.math.columbia.edu/tag/0H88)
* [Stacks Project, Tag 01SB](https://stacks.math.columbia.edu/tag/01SB)
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits TopologicalSpace AlgebraicGeometry

namespace DCAG.AlgebraicGeometry.QcohOverAlgebra

variable {S : Scheme.{u}}
  {A : Sheaf (Opens.grothendieckTopology S.toPresheafedSpace.carrier) RingCat.{u}}
  (α : S.ringCatSheaf ⟶ A)

/-! ### Restriction of scalars and restriction to a slice -/

/-- The restriction of the morphism `α : 𝒪_S ⟶ A` to an open `W`. -/
noncomputable def overHom (W : S.Opens) : S.ringCatSheaf.over W ⟶ A.over W :=
  (GrothendieckTopology.overPullback _ RingCat.{u} W).map α

/-- Restriction of scalars of the free `A`-module of rank one commutes with restriction to an open.
-/
theorem restrictScalars_over_unit (W : S.Opens) :
    (SheafOfModules.restrictScalars.{u} (overHom α W)).obj (SheafOfModules.unit (A.over W)) =
      SheafOfModules.over
        ((SheafOfModules.restrictScalars.{u} α).obj (SheafOfModules.unit A)) W :=
  rfl

/-! ### From the slice over an open to an open subscheme of it -/

/-- For opens `V ≤ W` of `S`, the functor from modules over the restriction of `A` to `W` to
`𝒪_V`-modules on `V`: restriction of scalars and restriction to `V`. -/
noncomputable def overRestrict {V W : S.Opens} (h : V ≤ W) :
    SheafOfModules.{u} (A.over W) ⥤ V.toScheme.Modules :=
  SheafOfModules.restrictScalars.{u} (overHom α W) ⋙ (Scheme.Modules.overEquiv W).functor ⋙
    Scheme.Modules.restrictFunctor (S.homOfLE h)

/-- The functor `overRestrict` preserves colimits. -/
instance preservesColimitsOfSize_overRestrict {V W : S.Opens} (h : V ≤ W) :
    PreservesColimitsOfSize.{u, u} (overRestrict α h) :=
  inferInstanceAs (PreservesColimitsOfSize.{u, u}
    (SheafOfModules.restrictScalars.{u} (overHom α W) ⋙ (Scheme.Modules.overEquiv W).functor ⋙
      Scheme.Modules.restrictFunctor (S.homOfLE h)))

/-- For an `𝒪_S`-module `N` and opens `V ≤ W`, the restriction of `N` to `W` and then to `V` is the
restriction to `V`. -/
noncomputable def overRestrictIso (N : S.Modules) {V W : S.Opens} (h : V ≤ W) :
    (Scheme.Modules.restrictFunctor (S.homOfLE h)).obj
        ((Scheme.Modules.overEquiv W).functor.obj
          ((SheafOfModules.overFunctor S.ringCatSheaf W).obj N)) ≅
      (Scheme.Modules.restrictFunctor V.ι).obj N :=
  (Scheme.Modules.restrictFunctor (S.homOfLE h)).mapIso
      ((Scheme.Modules.overFunctorEquiv W).app N) ≪≫
    ((Scheme.Modules.restrictFunctorComp (S.homOfLE h) W.ι).app N).symm ≪≫
      (Scheme.Modules.restrictFunctorCongr (S.homOfLE_ι h)).app N

/-! ### The local statement -/

/-- Let `A` be quasi-coherent over `𝒪_S` and `V ≤ W` opens of `S`. If the `A`-module `G` has a
presentation on `W`, its restriction to `V` is quasi-coherent as an `𝒪_V`-module. -/
theorem isQuasicoherent_restrict_of_presentation
    (hA : ((SheafOfModules.restrictScalars.{u} α).obj (SheafOfModules.unit A)).IsQuasicoherent)
    {V W : S.Opens} (h : V ≤ W) (G : SheafOfModules.{u} A)
    (P : (SheafOfModules.over G W).Presentation) :
    ((Scheme.Modules.restrictFunctor V.ι).obj
      ((SheafOfModules.restrictScalars.{u} α).obj G)).IsQuasicoherent := by
  have _hA := hA
  have _hsmall : PreservesColimitsOfSize.{0, 0} (overRestrict α h) :=
    preservesSmallestColimits_of_preservesColimits.{u, u} _
  have hunit : ((overRestrict α h).obj (SheafOfModules.unit (A.over W))).IsQuasicoherent := by
    have h1 : ((Scheme.Modules.restrictFunctor V.ι).obj
        ((SheafOfModules.restrictScalars.{u} α).obj (SheafOfModules.unit A))).IsQuasicoherent :=
      Scheme.Modules.isQuasicoherent_restrictFunctor V.ι _
    refine (SheafOfModules.isQuasicoherent V.toScheme.ringCatSheaf).prop_of_iso ?_ h1
    exact (overRestrictIso ((SheafOfModules.restrictScalars.{u} α).obj
      (SheafOfModules.unit A)) h).symm
  have hfree : ∀ I : Type u,
      ((overRestrict α h).obj (SheafOfModules.free.{u} (R := A.over W) I)).IsQuasicoherent :=
    fun I ↦ QuasicoherentColimits.isQuasicoherent_of_isColimit (fun _ ↦ hunit)
      (isColimitOfPreserves (overRestrict α h) (SheafOfModules.isColimitFreeCofan I))
  have key : ((overRestrict α h).obj (SheafOfModules.over G W)).IsQuasicoherent := by
    refine QuasicoherentColimits.isQuasicoherent_of_isColimit ?_
      (isColimitOfPreserves (overRestrict α h) P.isColimit)
    rintro (_ | _)
    · exact hfree _
    · exact hfree _
  refine (SheafOfModules.isQuasicoherent V.toScheme.ringCatSheaf).prop_of_iso ?_ key
  exact overRestrictIso ((SheafOfModules.restrictScalars.{u} α).obj G) h

/-! ### The theorem -/

/-- **Stacks 0H88, one implication.** Let `A` be a sheaf of `𝒪_S`-algebras that is quasi-coherent as
an `𝒪_S`-module. A quasi-coherent `A`-module is quasi-coherent as an `𝒪_S`-module. -/
theorem isQuasicoherent_restrictScalars
    (hA : ((SheafOfModules.restrictScalars.{u} α).obj (SheafOfModules.unit A)).IsQuasicoherent)
    (G : SheafOfModules.{u} A) [G.IsQuasicoherent] :
    ((SheafOfModules.restrictScalars.{u} α).obj G).IsQuasicoherent := by
  obtain ⟨q⟩ := SheafOfModules.IsQuasicoherent.nonempty_quasicoherentData (M := G)
  have hcov : IsOpenCover q.X := (Opens.coversTop_iff _ q.X).mp q.coversTop
  refine AffinePushforward.isQuasicoherent_of_presentations _ _
    (S.isBasis_affineOpens.isOpenCover_mem_and_le hcov) fun W ↦ ?_
  obtain ⟨⟨V, i⟩, hVaff, hle⟩ := W
  have hV : IsAffineOpen (V : S.Opens) := hVaff
  have _hqc := isQuasicoherent_restrict_of_presentation α hA hle G (q.presentation i)
  exact (AffinePushforward.nonempty_presentation_of_isoSpec hV.isoSpec _).some

/-- For an affine morphism `f : X ⟶ S`, a quasi-coherent `f_* 𝒪_X`-module is quasi-coherent as an
`𝒪_S`-module. -/
theorem isQuasicoherent_restrictScalars_pushforwardModules {X : Scheme.{u}} (f : X ⟶ S)
    [IsAffineHom f]
    (G : SheafOfModules.{u} (AffineQcohPushforward.pushforwardRing f.base X.ringCatSheaf))
    [G.IsQuasicoherent] :
    ((SheafOfModules.restrictScalars f.toRingCatSheafHom).obj G).IsQuasicoherent :=
  isQuasicoherent_restrictScalars
    (A := AffineQcohPushforward.pushforwardRing f.base X.ringCatSheaf) f.toRingCatSheafHom
    (AffineQcohPushforward.isQuasicoherent_restrictScalars_pushforwardRing f) G

end DCAG.AlgebraicGeometry.QcohOverAlgebra

end
