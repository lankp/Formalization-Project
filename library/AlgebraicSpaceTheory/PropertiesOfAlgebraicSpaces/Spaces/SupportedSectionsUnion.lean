/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SupportedSectionsUnion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.PointsOfFibresBaseChange
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.PointsOfFibresFiniteDecent
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.FieldFibreConditions
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.EtaleLocalAtSource
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiFiniteLocus
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiFiniteLocusBaseChange
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.UnramifiedDiagonal
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.UniversallyInjective.Basic
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Dimension
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenSubspaceGeneralizations
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullbackCompIsoEtaleRestriction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Support.CompatibleEtaleCharts
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SupportedQuotientNoSupportedSections
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SupportedSectionsEtaleRestriction
public import SchemeTheory.MorphismsOfSchemes.QuasiFinite.BaseChange

/-!
# Sections supported on a union, and supported sections after an étale pullback

Let `X` be an algebraic space over `S` and let `T₁` and `T₂` be subsets of its points. A section of
an `𝒪_X`-module supported on `T₁ ∪ T₂` need not be supported on `T₂` alone; it is so as soon as,
over the part of `X` lying off `T₂`, the module has no nonzero local section supported on `T₁`.

## Main results

* `AlgebraicGeometry.Space.supportedSectionsSubmodule_union_eq_of_isEtale`: for `T₂` closed and an
  étale `j : V ⟶ X` carrying exactly the points off `T₂`, if `M|_V` has no nonzero local section
  supported on `|j|⁻¹T₁` then the sections of `M` supported on `T₁ ∪ T₂` are those supported on
  `T₂`.
* `AlgebraicGeometry.Space.hasNoSectionsSupportedIn_etaleModulePullback`: having no nonzero local
  section supported on `T` passes to the étale pullback, at the inverse image of `T`.
* `AlgebraicGeometry.Space.hasNoSectionsSupportedIn_of_iso`: it is invariant under an isomorphism of
  modules.
* `AlgebraicGeometry.Space.etaleModulePullbackModulePullbackIso`: the étale pullback of a pullback
  is the pullback along the composite, as the étale pullback of Stacks 03LV.
* `AlgebraicGeometry.Space.etaleModulePullback_map_supportedSections_ι_eq_zero` and
  `AlgebraicGeometry.Space.isIso_etaleModulePullback_map_modulePullback_map_cokernelProjection`:
  along a pullback no point of whose source lies over `T`, the inclusion of the sections supported
  on `T` becomes zero and the projection onto the quotient by them becomes an isomorphism.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

/-! ### Supported sections and étale pullback -/

/-- Having no nonzero local section supported on `T` passes to an étale pullback. For an étale
`h : V ⟶ X` and an `𝒪_X`-module `M` with no nonzero local section supported on `T`, the pullback
`M|_V` has no nonzero local section supported on `|h|⁻¹T`. -/
theorem hasNoSectionsSupportedIn_etaleModulePullback
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {V X : AlgebraicSpaces B S hS} (h : V ⟶ X) (hh : IsEtale B S hS h.hom)
    (T : Set (points B S hS X.1)) (M : Modules.{u, u} B S hS X.1 X.2)
    (hM : HasNoSectionsSupportedIn B S hS X T M) :
    HasNoSectionsSupportedIn B S hS V (pointsMap B S hS V.1 h.hom ⁻¹' T)
      ((etaleModulePullback B S hS h hh).obj M) := fun W s hs ↦
  hM ((smallEtalePostcomp B S hS h hh).obj W) s
    ((sectionSupportedIn_etaleModulePullback_iff B S hS h hh T M W s).mp hs)

/-- Having no nonzero local section supported on `T` is invariant under isomorphisms of modules. -/
theorem hasNoSectionsSupportedIn_of_iso
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X : AlgebraicSpaces B S hS} (T : Set (points B S hS X.1))
    {M N : Modules.{u, u} B S hS X.1 X.2} (ψ : M ≅ N)
    (hN : HasNoSectionsSupportedIn B S hS X T N) :
    HasNoSectionsSupportedIn B S hS X T M :=
  hasNoSectionsSupportedIn_of_injective T ψ.hom
    (fun W ↦ by
      let : Mono ((SheafOfModules.forget _).mapIso ψ).hom :=
        @IsIso.mono_of_iso _ _ _ _ _ (Iso.isIso_hom _)
      exact PresheafOfModules.injective_of_mono ((SheafOfModules.forget _).mapIso ψ).hom
        (op W)) hN

/-- The étale restriction of an inverse image is the inverse image of an étale restriction, for a
commutative square of algebraic spaces with two étale sides (Stacks 03LU and 03LW). -/
def etaleModulePullbackModulePullbackIso
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {V Q X : AlgebraicSpaces B S hS} (j : V ⟶ Q) (hj : IsEtale B S hS j.hom) (q : Q ⟶ X)
    (hjq : IsEtale B S hS (j ≫ q).hom) (M : Modules.{u, u} B S hS X.1 X.2) :
    (etaleModulePullback B S hS j hj).obj ((modulePullback B S hS q).obj M) ≅
      (etaleModulePullback B S hS (j ≫ q) hjq).obj M :=
  (((modulePullbackIsoEtaleModulePullback B S hS j hj).app
      ((modulePullback B S hS q).obj M)).symm.trans
    ((modulePullbackCompIso B S hS j q).app M)).trans
      ((modulePullbackIsoEtaleModulePullback B S hS (j ≫ q) hjq).app M)

/-- A pullback inherits having no nonzero local section supported on `T`, étale-locally. For an
étale `j : V ⟶ Q`, a morphism `q : Q ⟶ X` with `j ≫ q` étale and an `𝒪_X`-module `M` with no nonzero
local section supported on `T`, the étale restriction of `q^*M` to `V` has no nonzero local section
supported on `|j|⁻¹|q|⁻¹T`. -/
theorem hasNoSectionsSupportedIn_etaleModulePullback_modulePullback
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {V Q X : AlgebraicSpaces B S hS} (j : V ⟶ Q) (hj : IsEtale B S hS j.hom) (q : Q ⟶ X)
    (hjq : IsEtale B S hS (j ≫ q).hom) (T : Set (points B S hS X.1))
    (M : Modules.{u, u} B S hS X.1 X.2) (hM : HasNoSectionsSupportedIn B S hS X T M) :
    HasNoSectionsSupportedIn B S hS V
      (pointsMap B S hS V.1 j.hom ⁻¹' (pointsMap B S hS Q.1 q.hom ⁻¹' T))
      ((etaleModulePullback B S hS j hj).obj ((modulePullback B S hS q).obj M)) := by
  have hset : pointsMap B S hS V.1 (j ≫ q).hom ⁻¹' T =
      pointsMap B S hS V.1 j.hom ⁻¹' (pointsMap B S hS Q.1 q.hom ⁻¹' T) := by
    rw [ObjectProperty.FullSubcategory.comp_hom, pointsMap_comp, Set.preimage_comp]
  refine hasNoSectionsSupportedIn_of_iso B S hS _
    (etaleModulePullbackModulePullbackIso B S hS j hj q hjq M) ?_
  exact hset ▸ hasNoSectionsSupportedIn_etaleModulePullback B S hS (j ≫ q) hjq T M hM

/-! ### Sections supported on a union -/

/-- A section over a chart no point of which lies over `T₂` is supported on `T₁` if it is supported
on `T₁ ∪ T₂`. -/
theorem sectionSupportedIn_of_union_of_range_subset_compl
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X : AlgebraicSpaces B S hS} {T₁ T₂ : Set (points B S hS X.1)}
    {M : Modules.{u, u} B S hS X.1 X.2} {W : SmallEtale B S hS X.1} {s : M.val.obj (op W)}
    (hs : SectionSupportedIn B S hS X.1 X.2 (T₁ ∪ T₂) M W s)
    (hW : Set.range (pointsMap B S hS
      (yoneda.obj ((SmallEtale.toOver B S hS X.1).obj W)) W.1.hom) ⊆ T₂ᶜ) :
    SectionSupportedIn B S hS X.1 X.2 T₁ M W s :=
  fun x hx ↦ (hs hx).resolve_right (hW ⟨x, rfl⟩)

/-- Let `T₁` and `T₂` be sets of points of an algebraic space `X`, with `T₂` closed, let `j : V ⟶ X`
be an étale monomorphism whose points lie off `T₂` and through which every morphism from a
representable presheaf with all points off `T₂` factors, and let `M` be an `𝒪_X`-module whose étale
restriction to `V` has no nonzero local section supported on `|j|⁻¹T₁`. Then the sections of `M`
supported on `T₁ ∪ T₂` are those supported on `T₂`. -/
theorem supportedSectionsSubmodule_union_eq_of_isEtale
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {V X : AlgebraicSpaces B S hS} (j : V ⟶ X) (hj : IsEtale B S hS j.hom) [Mono j.hom]
    (T₁ T₂ : Set (points B S hS X.1)) (hT₂ : IsClosed T₂)
    (hfac : ∀ (A : BigFppfOver B S hS) (f : yoneda.obj A ⟶ X.1),
      Set.range (pointsMap B S hS (yoneda.obj A) f) ⊆ T₂ᶜ → ∃ g, g ≫ j.hom = f)
    (hVrange : Set.range (pointsMap B S hS V.1 j.hom) ⊆ T₂ᶜ)
    (M : Modules.{u, u} B S hS X.1 X.2)
    (hV : HasNoSectionsSupportedIn B S hS V (pointsMap B S hS V.1 j.hom ⁻¹' T₁)
      ((etaleModulePullback B S hS j hj).obj M)) :
    supportedSectionsSubmodule B S hS X.1 X.2 (T₁ ∪ T₂) M =
      supportedSectionsSubmodule B S hS X.1 X.2 T₂ M := by
  refine SheafOfModules.Submodule.ext (PresheafOfModules.Submodule.ext fun W₀ ↦ ?_)
  obtain ⟨W⟩ := W₀
  ext s
  refine Iff.trans (mem_supportedSectionsSubmodule_iff B S hS X.1 X.2 (T₁ ∪ T₂) M W s)
    (Iff.trans ?_ (mem_supportedSectionsSubmodule_iff B S hS X.1 X.2 T₂ M W s).symm)
  refine ⟨fun hs ↦ ?_, fun hs x hx ↦ Or.inr (hs hx)⟩
  refine sectionSupportedIn_of_restrict_eq_zero_of_imageInOpen B S hS X T₂ hT₂ M W s
    fun U i hi ↦ ?_
  obtain ⟨g, hg⟩ := hfac ((SmallEtale.toOver B S hS X.1).obj U) U.1.hom
    (range_pointsMap_subset_compl_of_imageInOpen B S hS X T₂ i hi)
  obtain ⟨U', m, e, he⟩ := exists_factorisation_smallEtalePostcomp B S hS j hj i g hg
  have hrange : Set.range (pointsMap B S hS
      (yoneda.obj ((SmallEtale.toOver B S hS X.1).obj ((smallEtalePostcomp B S hS j hj).obj U')))
      ((smallEtalePostcomp B S hS j hj).obj U').1.hom) ⊆ T₂ᶜ := by
    rintro y ⟨z, rfl⟩
    exact hVrange ⟨pointsMap B S hS _ U'.1.hom z,
      (congrFun (pointsMap_comp B S hS _ U'.1.hom j.hom) z).symm⟩
  exact map_op_eq_zero_of_comp_eq B S hS M he
    (hV U' _ ((sectionSupportedIn_etaleModulePullback_iff B S hS j hj T₁ M U' _).mpr
      (sectionSupportedIn_of_union_of_range_subset_compl B S hS
        (sectionSupportedIn_restrict m s hs) hrange)))

/-! ### The quotient by the supported sections after an étale pullback missing the subset -/

/-- Let `h : V ⟶ P` be an étale morphism of algebraic spaces no point of whose source lies over `T`.
Then the étale pullback along `h` of the inclusion of the sections of `N` supported on `T` is
zero. -/
theorem etaleModulePullback_map_supportedSections_ι_eq_zero
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {Vb P₁ : AlgebraicSpaces B S hS} (h : Vb ⟶ P₁) (hh : IsEtale B S hS h.hom)
    (T : Set (points B S hS P₁.1)) (N : Modules.{u, u} B S hS P₁.1 P₁.2)
    (hempty : pointsMap B S hS Vb.1 h.hom ⁻¹' T = ∅) :
    (etaleModulePullback.{u, u} B S hS h hh).map
      (supportedSectionsSubmodule B S hS P₁.1 P₁.2 T N).ι = 0 := by
  ext U x
  have hsupp : supportOfSection B S hS P₁.1 (moduleAddSheaf B S hS P₁.1 P₁.2 N)
      ((smallEtalePostcomp B S hS h hh).obj U.unop) x.1 = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.2 fun y hy ↦ ?_
    have hT := (mem_supportedSectionsSubmodule_iff B S hS P₁.1 P₁.2 T N
      ((smallEtalePostcomp B S hS h hh).obj U.unop) x.1).mp x.2 hy
    refine (Set.eq_empty_iff_forall_notMem.1 hempty) (pointsMap B S hS _ U.unop.1.hom y) ?_
    have he : pointsMap B S hS Vb.1 h.hom (pointsMap B S hS _ U.unop.1.hom y) =
        pointsMap B S hS _ ((smallEtalePostcomp B S hS h hh).obj U.unop).1.hom y :=
      (congrFun (pointsMap_comp B S hS _ U.unop.1.hom h.hom) y).symm
    exact Set.mem_preimage.mpr (by rw [he]; exact hT)
  exact eq_zero_of_supportOfSection_eq_empty (F := moduleAddSheaf B S hS P₁.1 P₁.2 N)
    ((smallEtalePostcomp B S hS h hh).obj U.unop) x.1 hsupp

/-- Let `j : V ⟶ Q` be étale and let `q : Q ⟶ P` be a morphism with `j ≫ q` étale and with no point
of `V` lying over `T`. For an `𝒪_P`-module `N`, the étale restriction to `V` of the pullback along
`q` of the projection `N ⟶ N/Γ_T(N)` is an isomorphism. -/
theorem isIso_etaleModulePullback_map_modulePullback_map_cokernelProjection
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {Vb Q P₁ : AlgebraicSpaces B S hS} (j : Vb ⟶ Q) (hj : IsEtale B S hS j.hom)
    (q : Q ⟶ P₁) (hjq : IsEtale B S hS (j ≫ q).hom)
    (T : Set (points B S hS P₁.1)) (N : Modules.{u, u} B S hS P₁.1 P₁.2)
    (hempty : pointsMap B S hS Vb.1 (j ≫ q).hom ⁻¹' T = ∅) :
    IsIso ((etaleModulePullback B S hS j hj).map
      ((modulePullback B S hS q).map
        (cokernel.π (supportedSectionsSubmodule B S hS P₁.1 P₁.2 T N).ι))) := by
  let ι := (supportedSectionsSubmodule B S hS P₁.1 P₁.2 T N).ι
  let G := etaleModulePullback.{u, u} B S hS (j ≫ q) hjq
  have hzero := etaleModulePullback_map_supportedSections_ι_eq_zero B S hS (j ≫ q) hjq T N hempty
  have hpres := preservesFiniteColimits_etaleModulePullback B S hS (j ≫ q) hjq
  have hiso1 : IsIso (G.map (cokernel.π ι)) := by
    have hcok : IsIso (G.map (cokernel.π ι) ≫ (PreservesCokernel.iso G ι).hom) := by
      rw [PreservesCokernel.π_iso_hom]
      exact cokernel.π_of_zero hzero
    exact IsIso.of_isIso_comp_right _ (PreservesCokernel.iso G ι).hom
  have hiso2 : IsIso ((modulePullback B S hS (j ≫ q)).map (cokernel.π ι)) :=
    (NatIso.isIso_map_iff (modulePullbackIsoEtaleModulePullback B S hS (j ≫ q) hjq) _).mpr hiso1
  have hiso3 : IsIso ((modulePullback B S hS q ⋙ modulePullback B S hS j).map (cokernel.π ι)) :=
    (NatIso.isIso_map_iff (modulePullbackCompIso B S hS j q) _).mpr hiso2
  exact (NatIso.isIso_map_iff (modulePullbackIsoEtaleModulePullback B S hS j hj) _).mp hiso3

end AlgebraicGeometry.Space
