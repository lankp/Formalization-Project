/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/EtaleSubmoduleGluing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentEtaleMorphism
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Submodule

/-!
# Restriction and glueing of submodules along étale morphisms

Let `X` be an algebraic space over `S` and let `M` be an `𝒪_X`-module. A submodule `N ⊆ M` has a
restriction `N|_Y ⊆ M|_Y` along an étale morphism `Y ⟶ X`. Conversely, submodules `Nᵢ ⊆ M|_{Yᵢ}` for
étale morphisms `Yᵢ ⟶ X` that are compatible are the restrictions of one submodule of `M`.

## Main definitions

* `AlgebraicGeometry.Space.etaleSubmoduleRestrict`: the restriction of a submodule.
* `AlgebraicGeometry.Space.etaleSubmoduleAlong`: the restriction along a morphism over `X`.
* `AlgebraicGeometry.Space.EtaleSubmoduleFamily.Compatible`: compatible families of submodules.
* `AlgebraicGeometry.Space.etaleSubmoduleGlue`: the glued submodule.

## Main results

* `AlgebraicGeometry.Space.etaleSubmoduleRestrict_etaleSubmoduleGlue`: the glued submodule of a
  compatible family restricts to its members.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

section Restrict

variable {X Y : AlgebraicSpaces B S hS} (g : Y ⟶ X) (hg : IsEtale B S hS g.hom)
  {M : Modules.{u, u} B S hS X.1 X.2}

/-- The restriction of a submodule `N ⊆ M` along an étale morphism `g : Y ⟶ X`. Its sections over a
chart `V` of `Y` are those of `N` over `V` as a chart of `X`. -/
def etaleSubmoduleRestrict (N : M.Submodule) :
    ((etaleModulePullback.{u, u} B S hS g hg).obj M).Submodule where
  obj V :=
    { carrier := {x | x ∈ N.obj (op ((smallEtalePostcomp B S hS g hg).obj V.unop))}
      zero_mem' := Submodule.zero_mem _
      add_mem' := fun h₁ h₂ ↦ Submodule.add_mem _ h₁ h₂
      smul_mem' := fun c _ h ↦ Submodule.smul_mem _ c h }
  map {V V'} f := fun _ hx ↦ N.map_mem ((smallEtalePostcomp B S hS g hg).map f.unop).op hx
  isSheaf := by
    rintro ⟨V⟩ s hs
    refine N.isSheaf (X := op ((smallEtalePostcomp B S hS g hg).obj V)) s ?_
    refine (SmallEtale.topology B S hS X.1).superset_covering ?_
      ((SmallEtale.coverPreserving_smallEtalePostcomp B S hS g hg).cover_preserve hs)
    rintro W w ⟨V', h, w', hh, rfl⟩
    have h' := N.map_mem w'.op hh
    change M.val.map (w' ≫ (smallEtalePostcomp B S hS g hg).map h).op s ∈ N.obj (op W)
    have e := PresheafOfModules.map_comp_apply M.val
      ((smallEtalePostcomp B S hS g hg).map h).op w'.op s
    rw [op_comp]
    exact e ▸ h'

/-- A section of `M|_Y` over `V` lies in `N|_Y` if and only if it lies in `N` over `V` as a chart of
`X`. -/
@[simp]
theorem mem_etaleSubmoduleRestrict_obj (N : M.Submodule) (V : SmallEtale B S hS Y.1)
    (s : M.val.obj (op ((smallEtalePostcomp B S hS g hg).obj V))) :
    s ∈ (etaleSubmoduleRestrict B S hS g hg N).obj (op V) ↔
      s ∈ N.obj (op ((smallEtalePostcomp B S hS g hg).obj V)) := Iff.rfl

/-- Let `k : Y ⟶ Z` and `h : Z ⟶ X` be étale and let `N` be a submodule of `M|_Z`. This is the
restriction of `N` to `Y`, as a submodule of the restriction of `M` along `k ≫ h`. -/
def etaleSubmoduleAlong {Z : AlgebraicSpaces B S hS} (k : Y ⟶ Z) (hk : IsEtale B S hS k.hom)
    (h : Z ⟶ X) (hh : IsEtale B S hS h.hom) (hkh : IsEtale B S hS (k ≫ h).hom)
    (N : ((etaleModulePullback.{u, u} B S hS h hh).obj M).Submodule) :
    ((etaleModulePullback.{u, u} B S hS (k ≫ h) hkh).obj M).Submodule where
  obj V :=
    { carrier := {x | x ∈ N.obj (op ((ringedSitePostcomp B S hS k hk).obj V.unop))}
      zero_mem' := Submodule.zero_mem _
      add_mem' := fun h₁ h₂ ↦ Submodule.add_mem _ h₁ h₂
      smul_mem' := fun c _ h ↦ Submodule.smul_mem _ c h }
  map {V V'} f := fun _ hx ↦ N.map_mem ((smallEtalePostcomp B S hS k hk).map f.unop).op hx
  isSheaf := by
    rintro ⟨V⟩ s hs
    refine N.isSheaf (X := op ((smallEtalePostcomp B S hS k hk).obj V)) s ?_
    refine (SmallEtale.topology B S hS Z.1).superset_covering ?_
      ((SmallEtale.coverPreserving_smallEtalePostcomp B S hS k hk).cover_preserve hs)
    rintro W w ⟨V', g, w', hg, rfl⟩
    have h' := N.map_mem w'.op hg
    have e := PresheafOfModules.map_comp_apply ((etaleModulePullback.{u, u} B S hS h hh).obj M).val
      ((ringedSitePostcomp B S hS k hk).map g).op w'.op s
    exact (congrArg (· ∈ N.obj (op W)) e).mpr h'

/-- The sheaf of modules of the restriction of a submodule is the étale restriction of that of the
submodule. -/
def etaleSubmoduleRestrictIso (N : M.Submodule) :
    (etaleSubmoduleRestrict B S hS g hg N).toSheafOfModules ≅
      (etaleModulePullback.{u, u} B S hS g hg).obj N.toSheafOfModules :=
  (SheafOfModules.fullyFaithfulForget _).preimageIso
    (PresheafOfModules.isoMk (fun _ ↦ Iso.refl _) (by intro A A' a; ext x; rfl))

/-- The sheaf of modules of `etaleSubmoduleAlong` is the étale restriction of that of the
submodule. -/
def etaleSubmoduleAlongIso {Z : AlgebraicSpaces B S hS} (k : Y ⟶ Z) (hk : IsEtale B S hS k.hom)
    (h : Z ⟶ X) (hh : IsEtale B S hS h.hom) (hkh : IsEtale B S hS (k ≫ h).hom)
    (N : ((etaleModulePullback.{u, u} B S hS h hh).obj M).Submodule) :
    (etaleSubmoduleAlong B S hS k hk h hh hkh N).toSheafOfModules ≅
      (etaleModulePullback.{u, u} B S hS k hk).obj N.toSheafOfModules :=
  (SheafOfModules.fullyFaithfulForget _).preimageIso
    (PresheafOfModules.isoMk (fun _ ↦ Iso.refl _) (by intro A A' a; ext x; rfl))

/-- A submodule of the étale restriction along `k ≫ h`, as a submodule of the iterated étale
restriction. -/
def etaleSubmoduleCompToIter {Z : AlgebraicSpaces B S hS} (k : Y ⟶ Z) (hk : IsEtale B S hS k.hom)
    (h : Z ⟶ X) (hh : IsEtale B S hS h.hom) (hkh : IsEtale B S hS (k ≫ h).hom)
    (N : ((etaleModulePullback.{u, u} B S hS (k ≫ h) hkh).obj M).Submodule) :
    ((etaleModulePullback.{u, u} B S hS k hk).obj
      ((etaleModulePullback.{u, u} B S hS h hh).obj M)).Submodule where
  obj V := N.obj V
  map f := N.map f
  isSheaf := by
    rintro ⟨V⟩ s hs
    refine N.isSheaf (X := op V) s ((SmallEtale.topology B S hS Y.1).superset_covering ?_ hs)
    intro W w hw
    exact hw

/-- A submodule of the iterated étale restriction, as a submodule of the étale restriction along
`k ≫ h`. -/
def etaleSubmoduleIterToComp {Z : AlgebraicSpaces B S hS} (k : Y ⟶ Z) (hk : IsEtale B S hS k.hom)
    (h : Z ⟶ X) (hh : IsEtale B S hS h.hom) (hkh : IsEtale B S hS (k ≫ h).hom)
    (N : ((etaleModulePullback.{u, u} B S hS k hk).obj
      ((etaleModulePullback.{u, u} B S hS h hh).obj M)).Submodule) :
    ((etaleModulePullback.{u, u} B S hS (k ≫ h) hkh).obj M).Submodule where
  obj V := N.obj V
  map f := N.map f
  isSheaf := by
    rintro ⟨V⟩ s hs
    refine N.isSheaf (X := op V) s ((SmallEtale.topology B S hS Y.1).superset_covering ?_ hs)
    intro W w hw
    exact hw

/-- The transport of a submodule of an étale restriction along an equality of étale morphisms. -/
def etaleSubmoduleCongr {a b : Y ⟶ X} (hab : a = b) (ha : IsEtale B S hS a.hom)
    (hb : IsEtale B S hS b.hom)
    (N : ((etaleModulePullback.{u, u} B S hS a ha).obj M).Submodule) :
    ((etaleModulePullback.{u, u} B S hS b hb).obj M).Submodule := by
  subst hab
  exact N

/-- The functor `etaleSubmoduleCompToIter` does not change the sheaf of modules of a submodule. -/
def etaleSubmoduleCompToIterIso {Z : AlgebraicSpaces B S hS} (k : Y ⟶ Z)
    (hk : IsEtale B S hS k.hom) (h : Z ⟶ X) (hh : IsEtale B S hS h.hom)
    (hkh : IsEtale B S hS (k ≫ h).hom)
    (N : ((etaleModulePullback.{u, u} B S hS (k ≫ h) hkh).obj M).Submodule) :
    (etaleSubmoduleCompToIter B S hS k hk h hh hkh N).toSheafOfModules ≅ N.toSheafOfModules :=
  (SheafOfModules.fullyFaithfulForget _).preimageIso
    (PresheafOfModules.isoMk (fun _ ↦ Iso.refl _) (by intro A A' a; ext x; rfl))

/-- The functor `etaleSubmoduleIterToComp` does not change the sheaf of modules of a submodule. -/
def etaleSubmoduleIterToCompIso {Z : AlgebraicSpaces B S hS} (k : Y ⟶ Z)
    (hk : IsEtale B S hS k.hom) (h : Z ⟶ X) (hh : IsEtale B S hS h.hom)
    (hkh : IsEtale B S hS (k ≫ h).hom)
    (N : ((etaleModulePullback.{u, u} B S hS k hk).obj
      ((etaleModulePullback.{u, u} B S hS h hh).obj M)).Submodule) :
    (etaleSubmoduleIterToComp B S hS k hk h hh hkh N).toSheafOfModules ≅ N.toSheafOfModules :=
  (SheafOfModules.fullyFaithfulForget _).preimageIso
    (PresheafOfModules.isoMk (fun _ ↦ Iso.refl _) (by intro A A' a; ext x; rfl))

/-- The restriction of `K ⊆ M` along `h` and then along `k` is that along `k ≫ h`. -/
theorem etaleSubmoduleAlong_restrict {Z : AlgebraicSpaces B S hS} (k : Y ⟶ Z)
    (hk : IsEtale B S hS k.hom) (h : Z ⟶ X) (hh : IsEtale B S hS h.hom)
    (hkh : IsEtale B S hS (k ≫ h).hom) (K : M.Submodule) :
    etaleSubmoduleAlong B S hS k hk h hh hkh (etaleSubmoduleRestrict B S hS h hh K) =
      etaleSubmoduleRestrict B S hS (k ≫ h) hkh K := rfl

/-- The transport of a submodule along an equality of étale morphisms preserves quasi-coherence. -/
theorem isQuasicoherentOnSite_etaleSubmoduleCongr_iff {a b : Y ⟶ X} (hab : a = b)
    (ha : IsEtale B S hS a.hom) (hb : IsEtale B S hS b.hom)
    (N : ((etaleModulePullback.{u, u} B S hS a ha).obj M).Submodule) :
    (etaleSubmoduleCongr B S hS hab ha hb N).toSheafOfModules.IsQuasicoherentOnSite ↔
      N.toSheafOfModules.IsQuasicoherentOnSite := by
  subst hab
  exact Iff.rfl

/-- The transport of a submodule along an equality of étale morphisms preserves finite type. -/
theorem isFiniteType_etaleSubmoduleCongr_iff {a b : Y ⟶ X} (hab : a = b)
    (ha : IsEtale B S hS a.hom) (hb : IsEtale B S hS b.hom)
    (N : ((etaleModulePullback.{u, u} B S hS a ha).obj M).Submodule) :
    (etaleSubmoduleCongr B S hS hab ha hb N).toSheafOfModules.IsFiniteType ↔
      N.toSheafOfModules.IsFiniteType := by
  subst hab
  exact Iff.rfl

/-- The transport along `a = b` of the restriction of `K` along `a` is the restriction along `b`. -/
theorem etaleSubmoduleCongr_restrict {a b : Y ⟶ X} (hab : a = b)
    (ha : IsEtale B S hS a.hom) (hb : IsEtale B S hS b.hom) (K : M.Submodule) :
    etaleSubmoduleCongr B S hS hab ha hb (etaleSubmoduleRestrict B S hS a ha K) =
      etaleSubmoduleRestrict B S hS b hb K := by
  subst hab
  rfl

end Restrict

section Glue

variable {X : AlgebraicSpaces B S hS} {ι : Type*} (Y : ι → AlgebraicSpaces B S hS)
  (g : ∀ i, Y i ⟶ X) (hg : ∀ i, IsEtale B S hS (g i).hom)
  {M : Modules.{u, u} B S hS X.1 X.2}
  (N : ∀ i, ((etaleModulePullback.{u, u} B S hS (g i) (hg i)).obj M).Submodule)

/-- Let `gᵢ : Yᵢ ⟶ X` be étale and let `Nᵢ` be submodules of `M|_{Yᵢ}`. The family is compatible if
the restriction of sections of `M` along every morphism over `X` from a chart of `Yᵢ` to a chart of
`Yⱼ` maps `Nⱼ` into `Nᵢ`. -/
def EtaleSubmoduleFamily.Compatible : Prop :=
  ∀ (i j : ι) (V : (smallEtaleRingedSite B S hS (Y i).1 (Y i).2).C)
    (V' : (smallEtaleRingedSite B S hS (Y j).1 (Y j).2).C)
    (φ : (ringedSitePostcomp B S hS (g i) (hg i)).obj V ⟶
      (ringedSitePostcomp B S hS (g j) (hg j)).obj V')
    (t : M.val.obj (op ((ringedSitePostcomp B S hS (g j) (hg j)).obj V'))),
    t ∈ (N j).obj (op V') → M.val.map φ.op t ∈ (N i).obj (op V)

/-- The glued submodule of a family `Nᵢ ⊆ M|_{Yᵢ}`: the sections of `M` over a chart `T` whose
restriction along every morphism to `T` from a chart of some `Yᵢ` lies in `Nᵢ`. -/
def etaleSubmoduleGlue : M.Submodule where
  obj T :=
    { carrier := {s | ∀ (i : ι) (V : (smallEtaleRingedSite B S hS (Y i).1 (Y i).2).C)
        (φ : (ringedSitePostcomp B S hS (g i) (hg i)).obj V ⟶ T.unop),
          M.val.map φ.op s ∈ (N i).obj (op V)}
      add_mem' := fun {a b} ha hb i V φ ↦
        (congrArg (· ∈ (N i).obj (op V)) (map_add (M.val.map φ.op).hom a b)).mpr
          (Submodule.add_mem _ (ha i V φ) (hb i V φ))
      zero_mem' := fun i V φ ↦
        (congrArg (· ∈ (N i).obj (op V)) (map_zero (M.val.map φ.op).hom)).mpr
          (Submodule.zero_mem _)
      smul_mem' := fun r a ha i V φ ↦
        (PresheafOfModules.map_smul M.val φ.op r a) ▸ Submodule.smul_mem _ _ (ha i V φ) }
  map {T T'} f s hs i V φ :=
    (PresheafOfModules.map_comp_apply M.val f φ.op s) ▸ hs i V (φ ≫ f.unop)
  isSheaf := by
    rintro ⟨T⟩ s hs i V φ
    refine (N i).isSheaf (X := op V) (M.val.map φ.op s) ?_
    have hpb := (SmallEtale.topology B S hS X.1).pullback_stable φ hs
    have hlift := SmallEtale.smallEtalePostcomp_cover_lift B S hS (g i) (hg i) V _ hpb
    refine (SmallEtale.topology B S hS (Y i).1).superset_covering ?_ hlift
    intro Z ψ hψ
    change M.val.map ((ringedSitePostcomp B S hS (g i) (hg i)).map ψ).op
      (M.val.map φ.op s) ∈ (N i).obj (op Z)
    have e := PresheafOfModules.map_comp_apply M.val φ.op
      ((ringedSitePostcomp B S hS (g i) (hg i)).map ψ).op s
    have h := hψ i Z (𝟙 _)
    simp only [op_id, PresheafOfModules.map_id] at h
    rw [← e]
    exact h

/-- The restriction of the glued submodule of a compatible family to `Yₖ` is `Nₖ`. -/
theorem etaleSubmoduleRestrict_etaleSubmoduleGlue
    (hN : EtaleSubmoduleFamily.Compatible B S hS Y g hg N) (k : ι) :
    etaleSubmoduleRestrict B S hS (g k) (hg k) (etaleSubmoduleGlue B S hS Y g hg N) = N k := by
  refine SheafOfModules.Submodule.ext (PresheafOfModules.Submodule.ext fun V ↦ ?_)
  ext s
  refine ⟨fun hs ↦ ?_, fun hs i V' φ ↦ hN i k V' V.unop φ s hs⟩
  have h := hs k V.unop (𝟙 _)
  simp only [op_id, PresheafOfModules.map_id] at h
  exact h

end Glue

end AlgebraicGeometry.Space

end
