/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/NormInvertible/PullbackGenerator.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import Preliminaries.SheavesOfModules.InvertibleDual.Evaluation
public import SchemeTheory.PropertiesOfSchemes.InvertibleClasses.Basic
public import Preliminaries.SheavesOfModules.InvertiblePullbackFlat.SectionGenerator
public import Preliminaries.SheavesOfModules.PullbackInvertible.RingedSpace
public import Preliminaries.SheavesOfModules.PullbackSections.Nonvanishing
public import SchemeTheory.Divisors.NormAmple.Nonvanishing

/-!
# Pullback of local generators

Let `f : X ⟶ Y` be a morphism of schemes and `t` a generator of an `𝒪_Y`-module `L` over an open
`U`.

## Main definitions

* `DCAG.SheafOfModules.pullbackGenerator`: the pullback of `t`, a generator of `f^* L` over `f⁻¹U`.

## Main results

* `DCAG.SheafOfModules.bijective_smul_of_bijective_on_cover`: a section that generates over the
  members of an open cover of `U` generates over `U`.
* `DCAG.SheafOfModules.notMem_maximalIdeal_smul_top_pullbackUnit`: the pullback of a generator
  vanishes nowhere.
* `DCAG.SheafOfModules.generatorRatioUnit_pullbackGenerator`: the ratio of the pullbacks of two
  generators is the pullback of their ratio.

## References

* [Stacks Project, Tag 0BCY](https://stacks.math.columbia.edu/tag/0BCY)
* [Stacks Project, Tag 0098](https://stacks.math.columbia.edu/tag/0098)
* [Stacks Project, Tag 0B8M](https://stacks.math.columbia.edu/tag/0B8M)
* [Stacks Project, Tag 09NU](https://stacks.math.columbia.edu/tag/09NU)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open DCAG.SheafOfModules.TensorStalkRingedSpace RingedSpaceModuleAdjunction
open IsLocalRing (maximalIdeal)
open scoped TensorProduct

universe u

namespace DCAG.SheafOfModules

/-! ### Generation is local on the open -/

variable {X : RingedSpace.{u, u}}

/-- Restriction of sections composes. -/
theorem map_homOfLE_map_homOfLE (L : _root_.SheafOfModules.{u} (structureSheafRing X))
    {A B C : Opens X.carrier} (hBA : B ≤ A) (hCB : C ≤ B) (hCA : C ≤ A)
    (y : L.val.obj (op A)) :
    L.val.map (homOfLE hCB).op (L.val.map (homOfLE hBA).op y) =
      L.val.map (homOfLE hCA).op y :=
  (PresheafOfModules.map_comp_apply L.val (homOfLE hBA).op (homOfLE hCB).op y).symm.trans
    (PresheafOfModules.congr_map_apply L.val (Subsingleton.elim _ _) y)

/-- Restriction carries `c • t|_A` to `c|_B • t|_B`. -/
theorem map_homOfLE_smul_map_homOfLE (L : _root_.SheafOfModules.{u} (structureSheafRing X))
    {U : Opens X.carrier} (t : L.val.obj (op U)) {A B : Opens X.carrier} (hBA : B ≤ A)
    (hA : A ≤ U) (hB : B ≤ U) (c : X.presheaf.obj (op A)) :
    L.val.map (homOfLE hBA).op (c • L.val.map (homOfLE hA).op t) =
      X.presheaf.map (homOfLE hBA).op c • L.val.map (homOfLE hB).op t :=
  (PresheafOfModules.map_smul L.val (homOfLE hBA).op c (L.val.map (homOfLE hA).op t)).trans
    (congrArg (fun z ↦ X.presheaf.map (homOfLE hBA).op c • z)
      (map_homOfLE_map_homOfLE L hA hBA hB t))

/-- If `c • t|_A = y`, then restricting to `B ≤ A` gives `c|_B • t|_B = y|_B`. -/
private theorem restrict_smul_eq_of_smul_eq (L : _root_.SheafOfModules.{u} (structureSheafRing X))
    {U : Opens X.carrier} (t : L.val.obj (op U)) {A B : Opens X.carrier} (hBA : B ≤ A)
    (hA : A ≤ U) (hB : B ≤ U) (c : X.presheaf.obj (op A)) {y : L.val.obj (op A)}
    (h : c • L.val.map (homOfLE hA).op t = y) :
    X.presheaf.map (homOfLE hBA).op c • L.val.map (homOfLE hB).op t =
      L.val.map (homOfLE hBA).op y :=
  (map_homOfLE_smul_map_homOfLE L t hBA hA hB c).symm.trans
    (congrArg (L.val.map (homOfLE hBA).op) h)

/-- If multiplication against a section `t` of `L` over `U` is injective on every open inside each
member of an open cover of `U`, then it is injective on every open inside `U`. -/
theorem injective_smul_of_injective_on_cover
    (L : _root_.SheafOfModules.{u} (structureSheafRing X)) {U : Opens X.carrier}
    (t : L.val.obj (op U)) {ι : Type*} (W : ι → Opens X.carrier) (hWU : ∀ i, W i ≤ U)
    (hcov : U ≤ ⨆ i, W i)
    (hinj : ∀ (i : ι) (V : Opens X.carrier) (hV : V ≤ W i),
      Function.Injective fun c : X.presheaf.obj (op V) ↦
        c • L.val.map (homOfLE (hV.trans (hWU i))).op t)
    (V : Opens X.carrier) (hV : V ≤ U) :
    Function.Injective fun c : X.presheaf.obj (op V) ↦
      c • L.val.map (homOfLE hV).op t := by
  intro c c' hcc
  refine TopCat.Presheaf.section_ext (C := CommRingCat.{u})
    ⟨X.presheaf, X.IsSheaf⟩ V c c' fun z hz ↦ ?_
  obtain ⟨i, hi⟩ := Opens.mem_iSup.1 (hcov (hV hz))
  have hzi : z ∈ W i ⊓ V := ⟨hi, hz⟩
  have hWiV : W i ⊓ V ≤ W i := inf_le_left
  have key : X.presheaf.map (homOfLE (inf_le_right : W i ⊓ V ≤ V)).op c •
        L.val.map (homOfLE (hWiV.trans (hWU i))).op t =
      X.presheaf.map (homOfLE (inf_le_right : W i ⊓ V ≤ V)).op c' •
        L.val.map (homOfLE (hWiV.trans (hWU i))).op t :=
    (restrict_smul_eq_of_smul_eq L t inf_le_right hV (hWiV.trans (hWU i)) c hcc).trans
      (map_homOfLE_smul_map_homOfLE L t inf_le_right hV (hWiV.trans (hWU i)) c')
  rw [← X.presheaf.germ_res_apply (homOfLE (inf_le_right : W i ⊓ V ≤ V)) z hzi c,
    ← X.presheaf.germ_res_apply (homOfLE (inf_le_right : W i ⊓ V ≤ V)) z hzi c',
    (hinj i (W i ⊓ V) hWiV) key]

/-- Let `c • t|_A = m|_A` and `c' • t|_{A'} = m|_{A'}`. If multiplication against `t` is injective
on an open `B` in both, then `c` and `c'` agree there. -/
private theorem map_eq_map_of_smul_eq (L : _root_.SheafOfModules.{u} (structureSheafRing X))
    {U V : Opens X.carrier} (t : L.val.obj (op U)) (m : L.val.obj (op V)) {A A' B : Opens X.carrier}
    (hA : A ≤ U) (hA' : A' ≤ U) (hAV : A ≤ V) (hAV' : A' ≤ V) (hB : B ≤ A) (hB' : B ≤ A')
    (hinj : Function.Injective fun c : X.presheaf.obj (op B) ↦
      c • L.val.map (homOfLE (hB.trans hA)).op t)
    {c : X.presheaf.obj (op A)} {c' : X.presheaf.obj (op A')}
    (hc : c • L.val.map (homOfLE hA).op t = L.val.map (homOfLE hAV).op m)
    (hc' : c' • L.val.map (homOfLE hA').op t = L.val.map (homOfLE hAV').op m) :
    X.presheaf.map (homOfLE hB).op c = X.presheaf.map (homOfLE hB').op c' :=
  hinj (((restrict_smul_eq_of_smul_eq L t hB hA (hB.trans hA) c hc).trans
    (map_homOfLE_map_homOfLE L hAV hB (hB.trans hAV) m)).trans
      ((restrict_smul_eq_of_smul_eq L t hB' hA' (hB.trans hA) c' hc').trans
        (map_homOfLE_map_homOfLE L hAV' hB' (hB.trans hAV) m)).symm)

/-- If a section `t` of `L` over `U` generates `L` on every open inside each member of an open cover
of `U`, then every section of `L` over an open inside `U` is a multiple of `t`. -/
theorem surjective_smul_of_bijective_on_cover
    (L : _root_.SheafOfModules.{u} (structureSheafRing X)) {U : Opens X.carrier}
    (t : L.val.obj (op U)) {ι : Type*} (W : ι → Opens X.carrier) (hWU : ∀ i, W i ≤ U)
    (hcov : U ≤ ⨆ i, W i)
    (hbij : ∀ (i : ι) (V : Opens X.carrier) (hV : V ≤ W i),
      Function.Bijective fun c : X.presheaf.obj (op V) ↦
        c • L.val.map (homOfLE (hV.trans (hWU i))).op t)
    (V : Opens X.carrier) (hV : V ≤ U) :
    Function.Surjective fun c : X.presheaf.obj (op V) ↦
      c • L.val.map (homOfLE hV).op t := by
  classical
  intro m
  have local_preimage : ∀ z : V, ∃ (i : ι) (hz : z.val ∈ W i ⊓ V)
      (c : X.presheaf.obj (op (W i ⊓ V))),
      c • L.val.map (homOfLE ((inf_le_left : W i ⊓ V ≤ W i).trans (hWU i))).op t =
        L.val.map (homOfLE (inf_le_right : W i ⊓ V ≤ V)).op m := by
    intro z
    obtain ⟨i, hi⟩ := Opens.mem_iSup.1 (hcov (hV z.property))
    obtain ⟨c, hc⟩ := (hbij i (W i ⊓ V) inf_le_left).surjective
      (L.val.map (homOfLE (inf_le_right : W i ⊓ V ≤ V)).op m)
    exact ⟨i, ⟨hi, z.property⟩, c, hc⟩
  choose idx hzi c hc using local_preimage
  set A : V → Opens X.carrier := fun z ↦ W (idx z) ⊓ V
  have hAV : ∀ z : V, A z ≤ V := fun _ ↦ inf_le_right
  have hcovA : V ≤ ⨆ z, A z := fun z hz ↦ Opens.mem_iSup.2 ⟨⟨z, hz⟩, hzi ⟨z, hz⟩⟩
  have hcompat : TopCat.Presheaf.IsCompatible X.presheaf A c := fun z y ↦
    map_eq_map_of_smul_eq L (V := V) t m (inf_le_left.trans (hWU _))
      (inf_le_left.trans (hWU _)) (hAV z) (hAV y) inf_le_left inf_le_right
      (hbij (idx z) (A z ⊓ A y) (inf_le_left.trans inf_le_left)).injective (hc z) (hc y)
  obtain ⟨cV, hcV, -⟩ :=
    X.sheaf.existsUnique_gluing' A V (fun z ↦ homOfLE (hAV z)) hcovA c hcompat
  refine ⟨cV, ?_⟩
  refine (show TopCat.Sheaf AddCommGrpCat.{u} X.carrier from
    ⟨L.val.presheaf, _root_.SheafOfModules.isSheaf L⟩).eq_of_locally_eq'
    A V (fun z ↦ homOfLE (hAV z)) hcovA _ m fun z ↦ ?_
  exact (map_homOfLE_smul_map_homOfLE L t (hAV z) hV
      ((inf_le_left : A z ≤ W (idx z)).trans (hWU (idx z))) cV).trans
    ((congrArg (fun r : X.presheaf.obj (op (A z)) ↦
      r • L.val.map (homOfLE ((inf_le_left : A z ≤ W (idx z)).trans (hWU (idx z)))).op t)
      (hcV z)).trans (hc z))

/-- If a section `t` of `L` over `U` generates `L` on every open inside each member of an open cover
of `U`, then it generates `L` on every open inside `U`. -/
theorem bijective_smul_of_bijective_on_cover
    (L : _root_.SheafOfModules.{u} (structureSheafRing X)) {U : Opens X.carrier}
    (t : L.val.obj (op U)) {ι : Type*} (W : ι → Opens X.carrier) (hWU : ∀ i, W i ≤ U)
    (hcov : U ≤ ⨆ i, W i)
    (hbij : ∀ (i : ι) (V : Opens X.carrier) (hV : V ≤ W i),
      Function.Bijective fun c : X.presheaf.obj (op V) ↦
        c • L.val.map (homOfLE (hV.trans (hWU i))).op t)
    (V : Opens X.carrier) (hV : V ≤ U) :
    Function.Bijective fun c : X.presheaf.obj (op V) ↦
      c • L.val.map (homOfLE hV).op t :=
  ⟨injective_smul_of_injective_on_cover L t W hWU hcov (fun i V hV ↦ (hbij i V hV).1) V hV,
    surjective_smul_of_bijective_on_cover L t W hWU hcov hbij V hV⟩

/-! ### The germ of a pulled-back generator -/

variable {X Y : Scheme.{u}}

/-- The germ of the pullback of a local generator does not lie in the maximal ideal times the stalk.
-/
theorem notMem_maximalIdeal_smul_top_pullbackUnit (f : X ⟶ Y)
    (L : _root_.SheafOfModules.{u} (DCAG.RingedSpace.structureRingSheaf Y.toRingedSpace))
    (hL : IsInvertible Y.presheaf (structureSheafRing Y.toRingedSpace).property L)
    (U : Y.Opens) (s : GeneratorSections Y.toRingedSpace L U)
    (x : X.carrier) (hx : x ∈ f ⁻¹ᵁ U) :
    grpGerm X.toRingedSpace
        ((DCAG.RingedSpace.pullbackFunctor f.toLRSHom.toShHom).obj L).val x (f ⁻¹ᵁ U) hx
        (DCAG.RingedSpace.pullbackUnit f.toLRSHom.toShHom L (op U) s.val) ∉
      maximalIdeal (ringStalk X.toRingedSpace x) •
        (⊤ : Submodule (ringStalk X.toRingedSpace x)
          (grpStalk X.toRingedSpace
            ((DCAG.RingedSpace.pullbackFunctor f.toLRSHom.toShHom).obj L).val x)) := by
  have hxU : f.base x ∈ U := hx
  let _ : Algebra (ringStalk Y.toRingedSpace (f.base x)) (ringStalk X.toRingedSpace x) :=
    (f.toLRSHom.stalkMap x).hom.toAlgebra
  have _hlocal : IsLocalHom (algebraMap (ringStalk Y.toRingedSpace (f.base x))
      (ringStalk X.toRingedSpace x)) := f.toLRSHom.prop x
  obtain ⟨e, he⟩ := DCAG.RingedSpace.pullbackStalkFormula f.toLRSHom.toShHom L x
  have := hL
  intro hmem
  refine notMem_maximalIdeal_smul_top_of_generator L s (f.base x) hxU ?_
  refine (DCAG.NonvanishingPullback.mem_maximalIdeal_smul_iff_one_tmul
    (A := ringStalk Y.toRingedSpace (f.base x)) (B := ringStalk X.toRingedSpace x)
    (M := grpStalk Y.toRingedSpace L.val (f.base x))
    (grpGerm Y.toRingedSpace L.val (f.base x) U hxU s.val)).mpr ?_
  -- `he U hxU s.val` and the goal name the same germ in two spellings of the ringed space, so
  -- the transport is done by `congrArg` on the membership rather than by `rw`
  refine Eq.mp (congrArg (fun y ↦ y ∈ maximalIdeal (ringStalk X.toRingedSpace x) •
    (⊤ : Submodule (ringStalk X.toRingedSpace x) _)) (he U hxU s.val)) ?_
  exact (DCAG.NonvanishingPullback.mem_ideal_smul_top_iff_of_linearEquiv
    (maximalIdeal (ringStalk X.toRingedSpace x)) e _).mp hmem

/-! ### The pullback of a generator -/

/-- The unit of `f^* ⊣ f_*` carries a generator of `L` over `U` to a generator of `f^*L` over
`f⁻¹(U)`. -/
noncomputable def pullbackGenerator (f : X ⟶ Y) (L : Y.Modules)
    (hL : IsInvertible Y.presheaf (structureSheafRing Y.toRingedSpace).property L)
    (U : Y.Opens) (s : GeneratorSections Y.toRingedSpace L U) :
    GeneratorSections X.toRingedSpace ((modulePullback f.toLRSHom.toShHom).obj L)
      (f ⁻¹ᵁ U) := by
  classical
  refine ⟨DCAG.RingedSpace.pullbackUnit f.toLRSHom.toShHom L (op U) s.val, ?_⟩
  -- Tag 0B8L is stated at the `structureSheafRing` spelling of the structure sheaf; the two
  -- propositions are definitionally equal, so the instance is carried across by ascription.
  have hYinv : IsInvertible Y.toRingedSpace.sheaf.obj
      (structureSheafRing Y.toRingedSpace).property L := hL
  have hinv : IsInvertible X.presheaf (structureSheafRing X.toRingedSpace).property
      ((modulePullback f.toLRSHom.toShHom).obj L) :=
    DCAG.RingedSpace.modulePullback_isInvertible f.toLRSHom.toShHom L
  choose W hxW hWU hbij using fun z : (f ⁻¹ᵁ U : X.Opens) ↦
    exists_bijective_smul_of_germ_notMem_maximalIdeal_smul_top
      ((modulePullback f.toLRSHom.toShHom).obj L)
      (DCAG.RingedSpace.pullbackUnit f.toLRSHom.toShHom L (op U) s.val) z.val z.property
      (notMem_maximalIdeal_smul_top_pullbackUnit f L hL U s z.val z.property)
  exact bijective_smul_of_bijective_on_cover ((modulePullback f.toLRSHom.toShHom).obj L) _ W hWU
    (fun z hz ↦ Opens.mem_iSup.2 ⟨⟨z, hz⟩, hxW ⟨z, hz⟩⟩) hbij

/-- The section underlying `pullbackGenerator f L hL U s` is the image of `s` under the unit of
`f^* ⊣ f_*`. -/
@[simp]
theorem pullbackGenerator_val (f : X ⟶ Y) (L : Y.Modules)
    (hL : IsInvertible Y.presheaf (structureSheafRing Y.toRingedSpace).property L)
    (U : Y.Opens) (s : GeneratorSections Y.toRingedSpace L U) :
    (pullbackGenerator f L hL U s).val =
      DCAG.RingedSpace.pullbackUnit f.toLRSHom.toShHom L (op U) s.val :=
  rfl

/-- The pullback of a generator commutes with restriction. -/
theorem pullbackGenerator_restrict (f : X ⟶ Y) (L : Y.Modules)
    (hL : IsInvertible Y.presheaf (structureSheafRing Y.toRingedSpace).property L)
    {U V : Y.Opens} (h : V ≤ U) (s : GeneratorSections Y.toRingedSpace L U) :
    generatorRestrict ((modulePullback f.toLRSHom.toShHom).obj L)
        ((Opens.map f.base).map (homOfLE h)).le (pullbackGenerator f L hL U s) =
      pullbackGenerator f L hL V (generatorRestrict L h s) :=
  Subtype.ext
    (DCAG.RingedSpace.pullbackUnit_restrict f.toLRSHom.toShHom L (homOfLE h).op s.val)

/-- The transition unit of two pulled-back generators is the pullback of the transition unit
upstairs. -/
theorem generatorRatioUnit_pullbackGenerator (f : X ⟶ Y) (L : Y.Modules)
    (hL : IsInvertible Y.presheaf (structureSheafRing Y.toRingedSpace).property L)
    (U : Y.Opens) (s t : GeneratorSections Y.toRingedSpace L U) :
    generatorRatioUnit ((modulePullback f.toLRSHom.toShHom).obj L) (f ⁻¹ᵁ U)
        (pullbackGenerator f L hL U s) (pullbackGenerator f L hL U t) =
      Units.map (f.app U).hom.toMonoidHom (generatorRatioUnit L U s t) := by
  refine generatorRatioUnit_eq _ _ _ _ _ ?_
  change DCAG.RingedSpace.pullbackUnit f.toLRSHom.toShHom L (op U) t.val = _
  rw [generatorRatio_spec L U s t]
  exact DCAG.RingedSpace.pullbackUnit_smul f.toLRSHom.toShHom L (op U)
    (generatorRatio L U s t) s.val

end DCAG.SheafOfModules

end
