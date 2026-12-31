/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/MoreMorphisms/RelativeAssassin/GenericFibrePoints.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import SchemeTheory.Divisors.RelativeAssassinTwo.BaseChange
public import SchemeTheory.MoreOnFlatness.FiniteTypeII.ModuleFlatLocusFiniteType
public import SchemeTheory.MoreOnMorphisms.RelativeAssassin.FlatFibreSpecialization
public import SchemeTheory.MoreOnMorphisms.Surjective
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Relative associated points in the nearby fibres

Let `f : X ⟶ S` be locally of finite type and `F` a quasi-coherent `𝒪_X`-module of finite type.

## Main results

* `DCAG.RelativeAssassin.exists_open_closure_genericPoints_fibre_mem_relativeAssassin`: the closure
  of a point of the relative assassin has a nonempty open such that the generic points of its fibres
  are in the relative assassin.
* `DCAG.RelativeAssassin.exists_open_forall_not_associatedPoints_fibre_subset`: if the associated
  points of `F` in the generic fibre are not all in the open `U`, the same holds in the fibres over
  a nonempty open of the base.

## References

* [Stacks Project, Tag 05F1](05F1)
* [Stacks Project, Tag 05KN](05KN)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open RingedSpaceModuleAdjunction

universe u

namespace DCAG.RelativeAssassin

/-- The ideal sheaf of the reduced closed subscheme on the closure of `s`. -/
private def reducedPointClosure {S : Scheme.{u}} (s : S) : S.IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal (Closeds.closure ({s} : Set S))

/-- The image of the reduced closed subscheme on the closure of `s` is this closure. -/
private theorem range_subschemeι_reducedPointClosure {S : Scheme.{u}} (s : S) :
    Set.range (reducedPointClosure s).subschemeι = closure ({s} : Set S) := by
  rw [Scheme.IdealSheafData.range_subschemeι]
  simp [reducedPointClosure]

/-- The point `s` is the image of the generic point of the reduced closed subscheme on its closure.
-/
private theorem exists_isGenericPoint_reducedPointClosure {S : Scheme.{u}} (s : S) :
    ∃ y : (reducedPointClosure s).subscheme,
      (reducedPointClosure s).subschemeι y = s ∧ IsGenericPoint y Set.univ := by
  obtain ⟨y, hy⟩ : s ∈ Set.range (reducedPointClosure s).subschemeι := by
    rw [range_subschemeι_reducedPointClosure]
    exact subset_closure rfl
  refine ⟨y, hy, isGenericPoint_def.mpr ?_⟩
  rw [(reducedPointClosure s).subschemeι.isEmbedding.closure_eq_preimage_closure_image,
    Set.image_singleton, hy]
  rw [← range_subschemeι_reducedPointClosure]
  simp

/-- An integral scheme has finitely many weakly associated points. -/
private theorem schemeWeaklyAssociatedPoints_finite_of_isIntegral {Y : Scheme.{u}} [IsIntegral Y]
    (y : Y) : ∃ U : Y.Opens, y ∈ U ∧
      (DCAG.Divisors.schemeWeaklyAssociatedPoints Y ∩ (U : Set Y)).Finite := by
  refine ⟨⊤, Set.mem_univ y, ?_⟩
  rw [AlgebraicGeometry.weaklyAssociatedPointsOfScheme_eq_genericPoints,
    genericPoints_eq_singleton]
  simp

/-- A module over a field is flat. -/
private theorem flat_of_isField {R M : Type*} [CommRing R] [AddCommGroup M]
    (inst : Module R M) (hR : IsField R) : @Module.Flat R M _ _ inst := by
  let : Module R M := inst
  let : Field R := hR.toField
  exact Module.Flat.of_free

/-- A module is flat over the base at a point if the local ring of its image is a field. -/
private theorem isFlatOverAt_of_isField_stalk {X S : Scheme.{u}} (f : X ⟶ S) (F : X.Modules)
    (x : X) (hS : IsField (S.presheaf.stalk (f x))) :
    AlgebraicGeometry.IsFlatOverAt f.toLRSHom.toShHom F x :=
  flat_of_isField _ hS

/-- Over an integral base, a quasi-coherent module of finite type is flat on an open neighbourhood
of a point over the generic point. -/
private theorem exists_open_subset_flatLocus_of_isIntegral_base
    {X S : Scheme.{u}} (f : X ⟶ S) [LocallyOfFiniteType f]
    (F : X.Modules) [F.IsQuasicoherent] [F.IsFiniteType]
    [IsIntegral S] (x : X) (hx : f x ∈ genericPoints S) :
    ∃ U : X.Opens, x ∈ U ∧ (U : Set X) ⊆ AlgebraicGeometry.flatLocus f F := by
  have hopen : IsOpen (AlgebraicGeometry.flatLocus f F) :=
    AlgebraicGeometry.isOpen_flatLocus_of_locallyOfFiniteType f F
      schemeWeaklyAssociatedPoints_finite_of_isIntegral
  have hflat : AlgebraicGeometry.IsFlatOverAt f.toLRSHom.toShHom F x :=
    isFlatOverAt_of_isField_stalk f F x
      (isField_stalk_of_closure_mem_irreducibleComponents S (f x) hx)
  obtain ⟨U, hU, hUopen, hxU⟩ := isOpen_iff_forall_mem_open.mp hopen x hflat
  exact ⟨⟨U, hUopen⟩, hxU, hU⟩

/-- A closed immersion maps the closure of a point homeomorphically onto the closure of its image.
-/
private def closureHomeomorph {X X' : Scheme.{u}} (j : X' ⟶ X) [IsClosedImmersion j]
    (x' : X') (x : X) (hx : j x' = x) :
    closure ({x'} : Set X') ≃ₜ closure ({x} : Set X) := by
  have hpre : j ⁻¹' closure ({x} : Set X) = closure ({x'} : Set X') := by
    rw [← hx]
    simpa using
      (j.isClosedEmbedding.isEmbedding.closure_eq_preimage_closure_image ({x'} : Set X')).symm
  have hrange : closure ({x} : Set X) ⊆ Set.range j :=
    closure_minimal (Set.singleton_subset_iff.mpr ⟨x', hx⟩)
      j.isClosedEmbedding.isClosed_range
  exact (Homeomorph.setCongr hpre.symm).trans
    (j.isClosedEmbedding.isEmbedding.homeomorphOfSubsetRange hrange)

/-- A nonempty quasi-sober space has a generic point of an irreducible component. -/
private theorem genericPoints_nonempty {A : Type*} [TopologicalSpace A] [QuasiSober A]
    (a : A) : (genericPoints A).Nonempty :=
  ⟨(genericPoints.ofComponent
      ⟨irreducibleComponent a, irreducibleComponent_mem_irreducibleComponents a⟩).1,
    (genericPoints.ofComponent _).2⟩

/-- Let `ψ : A → B` be continuous and injective, and let `ψ a` be a generic point of a component of
a subspace `E` of `B` that contains the images of the generalizations of `a`.  Then `a` is a generic
point of a component of `A`. -/
private theorem mem_genericPoints_of_injective {A B : Type*} [TopologicalSpace A]
    [TopologicalSpace B] [QuasiSober A] [T0Space B] {E : Set B} {e : E}
    (he : e ∈ genericPoints E) {ψ : A → B} (hψ : Continuous ψ) (hψinj : Function.Injective ψ)
    {a : A} (ha : ψ a = e) (hE : ∀ z, z ⤳ a → ψ z ∈ E) : a ∈ genericPoints A := by
  refine mem_genericPoints_of_forall_specializes a fun z hz ↦ hψinj ?_
  have hspec : (⟨ψ z, hE z hz⟩ : E) ⤳ e := by
    rw [subtype_specializes_iff, ← ha]
    exact hz.map hψ
  rw [ha]
  exact congrArg Subtype.val (hspec.antisymm (specializes_iff_closure_subset.mpr
    (he.2 isIrreducible_singleton.closure hspec.closure_subset))).eq

/-- The projections of a point of `X ×_S Y` have the same image in `S`. -/
private theorem pullback_condition_apply {X Y S : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S)
    (z : pullback (C := Scheme.{u}) f g) : f (pullback.fst f g z) = g (pullback.snd f g z) := by
  simpa [Scheme.Hom.comp_apply] using
    congrArg (fun k : pullback (C := Scheme.{u}) f g ⟶ S ↦ k z)
      (Limits.pullback.condition (f := f) (g := g))

/-- Let `m : W ⟶ X` be injective and lie over `i : T ⟶ S`.  Let `m` map a point `z₀` of the fibre of
`W` over `t` to a generic point of a component of the part in `E` of the fibre of `f` over `i t`,
where `E` contains the images of the generalizations of `z₀`.  Then `z₀` is a generic point of a
component of the fibre of `W` over `t`. -/
private theorem mem_genericPoints_fiber_of_injective {W X T S : Scheme.{u}} (f : X ⟶ S)
    (g : W ⟶ T) (m : W ⟶ X) (i : T ⟶ S) (hm : Function.Injective m)
    (hcomm : ∀ w, f (m w) = i (g w)) (t : T) (s : S) (hs : i t = s) {E : Set X}
    (e : genericPoints (f.fiberι s ⁻¹' E : Set (f.fiber s))) (z₀ : g.fiber t)
    (hz₀ : m (g.fiberι t z₀) = f.fiberι s e.1.1) (hE : ∀ z, z ⤳ z₀ → m (g.fiberι t z) ∈ E) :
    z₀ ∈ genericPoints (g.fiber t) := by
  have hbase (z : g.fiber t) : f (m (g.fiberι t z)) = s := by
    rw [hcomm, g.apply_fiberι, hs]
  let ψ : g.fiber t → f.fiber s := fun z ↦
    (f.fiberHomeo s).symm ⟨m (g.fiberι t z), hbase z⟩
  have hψι (z : g.fiber t) : f.fiberι s (ψ z) = m (g.fiberι t z) := by simp [ψ]
  have hψz₀ : ψ z₀ = e.1.1 := by
    apply (f.fiberι s).isEmbedding.injective
    rw [hψι, hz₀]
  refine mem_genericPoints_of_injective e.2 (ψ := ψ) (a := z₀) ?_ (fun z₁ z₂ h ↦ ?_) hψz₀
    fun z hz ↦ ?_
  · exact (f.fiberHomeo s).symm.continuous_toFun.comp
      (continuous_induced_rng.mpr (m.continuous.comp (g.fiberι t).continuous))
  · apply (g.fiberι t).isEmbedding.injective
    apply hm
    simpa only [hψι] using congrArg (f.fiberι s) h
  · change f.fiberι s (ψ z) ∈ E
    rw [hψι]
    exact hE z hz

/-- Let `x'` be in the relative assassin of the base change of `F` along a closed immersion `i : T ⟶
S`, and `z` a generic point of a component of a fibre of the closure of `x'`, with the base change
of `F` flat over `T` at the image of `z`. Then the image of `z` in `X` is in the relative assassin
of `F`. -/
private theorem fst_subschemeι_fiberι_mem_relativeAssassin {X S T : Scheme.{u}}
    (f : X ⟶ S) [LocallyOfFiniteType f] (i : T ⟶ S) [IsClosedImmersion i]
    (F : X.Modules) [F.IsQuasicoherent] [F.IsFiniteType] (x' : pullback (C := Scheme.{u}) f i)
    (hx' : x' ∈ DCAG.Divisors.relativeAssassin (pullback.snd f i)
      ((Scheme.Modules.pullback (pullback.fst f i)).obj F)) (t : T)
    {z : ((reducedPointClosure x').subschemeι ≫ pullback.snd f i).fiber t}
    (hz : z ∈ genericPoints (((reducedPointClosure x').subschemeι ≫ pullback.snd f i).fiber t))
    (hflat : AlgebraicGeometry.IsFlatOverAt (pullback.snd f i).toLRSHom.toShHom
      ((Scheme.Modules.pullback (pullback.fst f i)).obj F) ((reducedPointClosure x').subschemeι
        (((reducedPointClosure x').subschemeι ≫ pullback.snd f i).fiberι t z))) :
    pullback.fst f i ((reducedPointClosure x').subschemeι
      (((reducedPointClosure x').subschemeι ≫ pullback.snd f i).fiberι t z)) ∈
        DCAG.Divisors.relativeAssassin f F := by
  have := isQuasicoherent_pullbackObj (pullback.fst f i) F
  have : ((Scheme.Modules.pullback (pullback.fst f i)).obj F).IsFiniteType :=
    AlgebraicGeometry.SheafOfModules.pullback_isFiniteType (pullback.fst f i).toLRSHom.toShHom F
  have h := mem_relativeAssassin_of_isGenericPoint_fibre_closure (pullback.snd f i) _ x' hx'
    (reducedPointClosure x') rfl t z hz hflat
  rw [← AlgebraicGeometry.preimage_relativeAssassin_eq_pullback_of_locallyQuasiFinite f i F] at h
  exact h

/-- A point `a` in the image of `k : Z ⟶ X` is the image of a point of the fibre of `k ≫ g` over `g
a`. -/
private theorem exists_apply_fiberι_eq {Z X T : Scheme.{u}} (k : Z ⟶ X) (g : X ⟶ T) {a : X}
    (ha : a ∈ Set.range k) : ∃ z : (k ≫ g).fiber (g a), k ((k ≫ g).fiberι (g a) z) = a := by
  obtain ⟨y, rfl⟩ := ha
  exact ⟨((k ≫ g).fiberHomeo _).symm ⟨y, rfl⟩, congrArg k ((k ≫ g).fiberι_fiberHomeo_symm _ _)⟩

/-- Let `x'` be in the relative assassin of the base change of `F` along a closed immersion `T ⟶ S`,
and `U` an open on which this base change is flat over `T`.  Then the generic points of the fibres
of the image of `U ∩ closure {x'}` in the closure of `ξ` are in the relative assassin of `F`. -/
private theorem fiberι_mem_relativeAssassin_of_subset_flatLocus {X S T : Scheme.{u}}
    (f : X ⟶ S) [LocallyOfFiniteType f] (i : T ⟶ S) [IsClosedImmersion i]
    (F : X.Modules) [F.IsQuasicoherent] [F.IsFiniteType] (x' : pullback (C := Scheme.{u}) f i)
    (hx' : x' ∈ DCAG.Divisors.relativeAssassin (pullback.snd f i)
      ((Scheme.Modules.pullback (pullback.fst f i)).obj F))
    (U : (pullback (C := Scheme.{u}) f i).Opens)
    (hU : (U : Set (pullback (C := Scheme.{u}) f i)) ⊆ AlgebraicGeometry.flatLocus
      (pullback.snd f i) ((Scheme.Modules.pullback (pullback.fst f i)).obj F))
    (ξ : X) (hξ : pullback.fst f i x' = ξ) (x : X)
    (η : genericPoints ((f.fiberι (f x)) ⁻¹' (Subtype.val ''
      (closureHomeomorph (pullback.fst f i) x' ξ hξ ''
        (Subtype.val ⁻¹' (U : Set (pullback (C := Scheme.{u}) f i))))) : Set (f.fiber (f x)))) :
    f.fiberι (f x) η.1.1 ∈ DCAG.Divisors.relativeAssassin f F := by
  let g := pullback.snd f i
  let j := pullback.fst f i
  let e := closureHomeomorph j x' ξ hξ
  let k := (reducedPointClosure x').subschemeι
  have hcond (z : pullback (C := Scheme.{u}) f i) : f (j z) = i (g z) :=
    pullback_condition_apply f i z
  have hk (y : (reducedPointClosure x').subscheme) : k y ∈ closure ({x'} : Set _) :=
    (range_subschemeι_reducedPointClosure x').le ⟨y, rfl⟩
  obtain ⟨_, ⟨a, ha, rfl⟩, hpη⟩ := η.1.2
  have hpη' : j a.1 = f.fiberι (f x) η.1.1 := hpη
  have hbase : i (g a.1) = f x :=
    (hcond a.1).symm.trans ((congrArg f hpη').trans (f.apply_fiberι _ _))
  obtain ⟨z, hz⟩ :=
    exists_apply_fiberι_eq k g ((range_subschemeι_reducedPointClosure x').ge a.2)
  let φ : (k ≫ g).fiber (g a.1) → closure ({ξ} : Set X) :=
    fun w ↦ e ⟨k ((k ≫ g).fiberι (g a.1) w), hk _⟩
  have hφ : Continuous φ := e.continuous.comp
    (continuous_induced_rng.mpr (k.continuous.comp ((k ≫ g).fiberι (g a.1)).continuous))
  have hgen := mem_genericPoints_fiber_of_injective f (k ≫ g) (k ≫ j) i
    (k ≫ j).isClosedEmbedding.injective (fun w ↦ hcond (k w)) (g a.1) (f x) hbase η z
    ((congrArg j hz).trans hpη') fun w hw ↦
      ⟨φ w, (hw.map hφ).mem_open (e.isOpenMap _ (U.2.preimage continuous_subtype_val))
        ⟨a, ha, congrArg e (Subtype.ext hz.symm)⟩, rfl⟩
  exact ((congrArg j hz).trans hpη') ▸
    fst_subschemeι_fiberι_mem_relativeAssassin f i F x' hx' (g a.1) hgen (hz.symm ▸ hU ha)

/-- Let `ξ` be in the relative assassin of `F`.  Then the closure of `ξ` has a nonempty open `V`
such that the generic points of the components of the nonempty fibres of `V` over `S` are in the
relative assassin of `F`. -/
@[stacks 05F1]
public theorem exists_open_closure_genericPoints_fibre_mem_relativeAssassin
    {X S : Scheme.{u}} (f : X ⟶ S) [LocallyOfFiniteType f]
    (F : X.Modules) [F.IsQuasicoherent] [F.IsFiniteType]
    (ξ : X) (hξ : ξ ∈ DCAG.Divisors.relativeAssassin f F) :
    ∃ V : Set (closure ({ξ} : Set X)), IsOpen V ∧ V.Nonempty ∧
      ∀ s ∈ f '' (Subtype.val '' V),
        ∀ η : genericPoints ((f.fiberι s) ⁻¹' (Subtype.val '' V) : Set (f.fiber s)),
          f.fiberι s η.1.1 ∈ DCAG.Divisors.relativeAssassin f F := by
  classical
  let D := reducedPointClosure (f ξ)
  let T := D.subscheme
  let i := D.subschemeι
  let f' := pullback.snd f i
  let j := pullback.fst f i
  let F' := (Scheme.Modules.pullback j).obj F
  have : F'.IsQuasicoherent := isQuasicoherent_pullbackObj j F
  have : F'.IsFiniteType := by
    dsimp [F']
    exact AlgebraicGeometry.SheafOfModules.pullback_isFiniteType j.toLRSHom.toShHom F
  have : IsIntegral T := isIntegral_subscheme_vanishingIdeal_closure (f ξ)
  obtain ⟨t₀, ht₀i, ht₀gen⟩ := exists_isGenericPoint_reducedPointClosure (f ξ)
  have ht₀ : t₀ ∈ genericPoints T := by
    simpa [genericPoints_eq_singleton] using ((genericPoint_spec T).eq ht₀gen).symm
  obtain ⟨x', hxj, hxt⟩ := Scheme.Pullback.exists_preimage_pullback ξ t₀ ht₀i.symm
  have hxpoint : f' x' = t₀ := by simpa [f'] using hxt
  have hxrel : x' ∈ DCAG.Divisors.relativeAssassin f' F' := by
    rw [← AlgebraicGeometry.preimage_relativeAssassin_eq_pullback_of_locallyQuasiFinite f i F]
    change j x' ∈ DCAG.Divisors.relativeAssassin f F
    exact hxj ▸ hξ
  obtain ⟨U, hx'U, hUflat⟩ :=
    exists_open_subset_flatLocus_of_isIntegral_base f' F' x' (by rwa [hxpoint])
  let e := closureHomeomorph j x' ξ hxj
  refine ⟨e '' (Subtype.val ⁻¹' (U : Set (pullback (C := Scheme.{u}) f i))),
    e.isOpenMap _ (U.2.preimage continuous_subtype_val),
    ⟨e ⟨x', subset_closure rfl⟩, ⟨x', subset_closure rfl⟩, hx'U, rfl⟩, ?_⟩
  rintro _ ⟨x, -, rfl⟩ η
  exact fiberι_mem_relativeAssassin_of_subset_flatLocus f i F x' hxrel U hUflat ξ hxj x η

/-- The generic point of `Y` is the generic point of an open `V` that contains it. -/
private theorem isGenericPoint_opens {Y : Scheme.{u}} {V : Y.Opens} {η : Y}
    (hη : IsGenericPoint η Set.univ) (hηV : η ∈ V) :
    IsGenericPoint (⟨η, hηV⟩ : V.toScheme) Set.univ := by
  refine (V.ι.isEmbedding.closure_eq_preimage_closure_image _).trans ?_
  have h : V.ι '' {⟨η, hηV⟩} = {η} := Set.image_singleton
  exact (congrArg (fun s ↦ V.ι ⁻¹' closure s) h).trans
    ((congrArg (V.ι ⁻¹' ·) hη.def).trans Set.preimage_univ)

/-- Let `h : Z ⟶ Y` be locally of finite type, `η` the generic point of `Y`, and `O` an open of
`Z` with a point over `η`.  Then the image of `O` contains a nonempty open of `Y`. -/
private theorem exists_open_subset_image_of_isGenericPoint {Z Y : Scheme.{u}} (h : Z ⟶ Y)
    [LocallyOfFiniteType h] (η : Y) (hη : IsGenericPoint η Set.univ)
    (O : Z.Opens) (z₀ : Z) (hz₀O : z₀ ∈ O) (hz₀ : h z₀ = η) :
    ∃ V : Y.Opens, (V : Set Y).Nonempty ∧ ∀ y ∈ V, ∃ w ∈ O, h w = y := by
  obtain ⟨V', hV', hηV', -⟩ :=
    exists_isAffineOpen_mem_and_subset (X := Y) (x := η) (U := ⊤) trivial
  obtain ⟨W, hW, hz₀W, hWle⟩ := exists_isAffineOpen_mem_and_subset (X := Z) (x := z₀)
    (show z₀ ∈ O ⊓ h ⁻¹ᵁ V' from ⟨hz₀O, show h z₀ ∈ V' from hz₀ ▸ hηV'⟩)
  have hWV' : W ≤ h ⁻¹ᵁ V' := fun w hw ↦ (hWle hw).2
  have : IsAffine W.toScheme := hW
  have : IsAffine V'.toScheme := hV'
  let g : W.toScheme ⟶ V'.toScheme := h.resLE V' W hWV'
  have : LocallyOfFiniteType g := by dsimp only [g]; infer_instance
  have hη' := isGenericPoint_opens hη hηV'
  have : IrreducibleSpace V'.toScheme := (irreducibleSpace_def _).mpr hη'.isIrreducible
  have hg (w : W.toScheme) : (g w).1 = h w.1 := h.coe_resLE_apply hWV' w
  obtain ⟨w₀, -⟩ : (⟨z₀, hz₀W⟩ : W.toScheme) ∈ Set.range (g.fiberι ⟨η, hηV'⟩) :=
    (g.range_fiberι _).ge (Subtype.ext ((hg _).trans hz₀))
  obtain ⟨V₁, ⟨y₁, hy₁⟩, hV₁⟩ :=
    exists_nonempty_open_surjective_baseChange g ⟨η, hηV'⟩ hη' ⟨w₀⟩
  refine ⟨V'.ι ''ᵁ V₁, ⟨y₁.1, V'.mem_ι_image_iff.mpr hy₁⟩, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨w, hw⟩ := (Scheme.Pullback.range_snd g V₁.ι).le (hV₁.surj (⟨y, hy⟩ : V₁.toScheme))
  exact ⟨w.1, (hWle w.2).1, (hg w).symm.trans (congrArg Subtype.val hw)⟩

/-- Let `f` be locally of finite type, and `x₀` a point of the open `O` over the generic point of
`Y`.  Then the image of `O ∩ closure {x₀}` contains a nonempty open of `Y`. -/
private theorem exists_open_subset_image_inter_closure {X Y : Scheme.{u}} (f : X ⟶ Y)
    [LocallyOfFiniteType f] (η : Y) (hη : IsGenericPoint η Set.univ)
    (x₀ : X) (hx₀ : f x₀ = η) (O : X.Opens) (hx₀O : x₀ ∈ O) :
    ∃ V : Y.Opens, (V : Set Y).Nonempty ∧
      ∀ y ∈ V, y ∈ f '' ((O : Set X) ∩ closure ({x₀} : Set X)) := by
  let Z : X.IdealSheafData := reducedPointClosure x₀
  have hZ : Set.range Z.subschemeι = closure ({x₀} : Set X) :=
    range_subschemeι_reducedPointClosure x₀
  obtain ⟨z₀, hz₀⟩ : x₀ ∈ Set.range Z.subschemeι := by
    rw [hZ]
    exact subset_closure rfl
  obtain ⟨V, hV, hVimg⟩ := exists_open_subset_image_of_isGenericPoint (Z.subschemeι ≫ f) η hη
    (Z.subschemeι ⁻¹ᵁ O) z₀ (by change Z.subschemeι z₀ ∈ O; rwa [hz₀])
    (by change f (Z.subschemeι z₀) = η; rwa [hz₀])
  refine ⟨V, hV, fun y hy ↦ ?_⟩
  obtain ⟨w, hwO, rfl⟩ := hVimg y hy
  exact ⟨Z.subschemeι w, ⟨hwO, hZ ▸ ⟨w, rfl⟩⟩, rfl⟩

/-- The intersection of an open and a closed subset of a quasi-sober space that contains a point has
a generic point of an irreducible component. -/
private theorem exists_mem_genericPoints_inter {A : Type*} [TopologicalSpace A] [QuasiSober A]
    {O C : Set A} (hO : IsOpen O) (hC : IsClosed C) (h : (O ∩ C).Nonempty) :
    (genericPoints ↥(O ∩ C)).Nonempty := by
  have : QuasiSober O := hO.isOpenEmbedding_subtypeVal.quasiSober
  have : QuasiSober ↥(O ∩ C) := QuasiSober.inter_of_isClosed_of_quasiSober_left _ hC
  exact genericPoints_nonempty ⟨_, h.some_mem⟩

/-- Let `f : X ⟶ Y` be of finite type with `Y` irreducible, `F` a quasi-coherent module of finite
type on `X`, and `U` an open of `X`.  If the associated points of `F` in the generic fibre are not
all in `U`, then the same holds in the fibres over a nonempty open of `Y`. -/
@[stacks 05KN, ega "IV 1.8.6" "second assertion"]
public theorem exists_open_forall_not_associatedPoints_fibre_subset {X Y : Scheme.{u}}
    (f : X ⟶ Y) [LocallyOfFiniteType f] [QuasiCompact f]
    (F : X.Modules) [F.IsQuasicoherent] [F.IsFiniteType] (U : X.Opens)
    [IrreducibleSpace Y] (η : Y) (hη : IsGenericPoint η Set.univ)
    (hηU : ¬ DCAG.Divisors.associatedPoints
        ((Scheme.Modules.pullback (f.fiberι η)).obj F) ⊆ f.fiberι η ⁻¹' (U : Set X)) :
    ∃ V : Y.Opens, (V : Set Y).Nonempty ∧ ∀ y ∈ V,
      ¬ DCAG.Divisors.associatedPoints
        ((Scheme.Modules.pullback (f.fiberι y)).obj F) ⊆ f.fiberι y ⁻¹' (U : Set X) := by
  obtain ⟨ξ, hξass, hξU⟩ := Set.not_subset.mp hηU
  set x₀ : X := f.fiberι η ξ
  obtain ⟨V₀, hV₀, ⟨v, hv⟩, hV₀prop⟩ :=
    exists_open_closure_genericPoints_fibre_mem_relativeAssassin f F x₀
      ((DCAG.Divisors.mem_associatedPoints_fiber_iff_mem_relativeAssassin f F η ξ).mp hξass)
  obtain ⟨O, hO, rfl⟩ := isOpen_induced_iff.mp hV₀
  obtain ⟨V, hVne, hV⟩ := exists_open_subset_image_inter_closure f η hη x₀ (f.apply_fiberι η ξ)
    ⟨O, hO⟩ ((specializes_iff_mem_closure.mpr v.2).mem_open hO hv)
  refine ⟨V, hVne, fun y hy ↦ ?_⟩
  have himage := Subtype.image_preimage_coe (closure ({x₀} : Set X)) O
  rw [Set.inter_comm] at himage
  rw [himage] at hV₀prop
  obtain ⟨x, hx, rfl⟩ := hV y hy
  obtain ⟨b, hb⟩ : x ∈ Set.range (f.fiberι (f x)) := (f.range_fiberι (f x)).ge rfl
  obtain ⟨c, hc⟩ := exists_mem_genericPoints_inter
    (hO.preimage (f.fiberι (f x)).continuous)
    (isClosed_closure.preimage (f.fiberι (f x)).continuous) ⟨b, by rwa [← hb] at hx⟩
  refine Set.not_subset.mpr ⟨c.1,
    (DCAG.Divisors.mem_associatedPoints_fiber_iff_mem_relativeAssassin f F _ c.1).mpr
      (hV₀prop _ ⟨x, hx, rfl⟩ ⟨c, hc⟩), fun hcU ↦
        hξU ((specializes_iff_mem_closure.mpr c.2.2).mem_open U.2 hcU)⟩

end DCAG.RelativeAssassin
