/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Topologies/QuasicoherentOnSiteOfPresentation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Topologies.GlobalPresentationOfPresentation
public import Preliminaries.ModulesOnSites.Topologies.UliftForPresentationColimits

/-!
# Quasi-coherence on a site and Mathlib's quasi-coherence

## Main results

* `SheafOfModules.isQuasicoherentOnSite_of_isQuasicoherent`: Mathlib's quasi-coherence implies
  `SheafOfModules.IsQuasicoherentOnSite`.
* `SheafOfModules.isQuasicoherent_iff_isQuasicoherentOnSite`: the two agree if the objects and
  morphisms of the site are small relative to the modules.

## References

* [Stacks Project, Tag 03DL](https://stacks.math.columbia.edu/tag/03DL)
* [Stacks Project, Tag 03DN](https://stacks.math.columbia.edu/tag/03DN)
* [Stacks Project, Tag 01BD](https://stacks.math.columbia.edu/tag/01BD)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe r v u

namespace SheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

/-- The lift of sheaves of modules to a larger universe preserves small colimits. -/
public theorem preservesColimitsOfSize_uliftForPresentationFunctor' (R : Sheaf J RingCat.{r})
    [HasWeakSheafify J AddCommGrpCat.{r}] [J.WEqualsLocallyBijective AddCommGrpCat.{r}] :
    PreservesColimitsOfSize.{r, r}
      (uliftForPresentationFunctor.{u, v, r, r, max u v r} (R := R)) := by
  have : HasSheafify J AddCommGrpCat.{max u v r} :=
    GrothendieckTopology.hasSheafify_addCommGrpCat.{max u v r} _
  have : J.WEqualsLocallyBijective AddCommGrpCat.{max u v r} :=
    AlgebraicGeometry.SheafOfModules.wEqualsLocallyBijective_addCommGrpCat.{max u v r} _
  refine ⟨fun {K} _ => ?_⟩
  have : PreservesColimitsOfShape K (toSheaf.{r} R) :=
    (preservesColimitsOfSize_of_univLE.{max u r, r, r, r} _).preservesColimitsOfShape
  have : PreservesColimitsOfShape K (toSheaf.{max u v r} R) :=
    (preservesColimitsOfSize_of_univLE.{max u v r, max u v r, r, r} _).preservesColimitsOfShape
  exact preservesColimitsOfShape_uliftForPresentationFunctor.{r, r, max u v r, r, r, v, u} R K

/-- A sheaf of modules with a `SheafOfModules.Presentation` has a global presentation. -/
public theorem Presentation.hasGlobalPresentation {R : Sheaf J RingCat.{r}}
    [HasSheafify J AddCommGrpCat.{r}] [J.WEqualsLocallyBijective AddCommGrpCat.{r}]
    {M : SheafOfModules.{r} R} (P : M.Presentation) : M.HasGlobalPresentation :=
  HasGlobalPresentation.of_presentation_of_preservesColimits
    (preservesColimitsOfSize_uliftForPresentationFunctor' R) P

section Quasicoherent

variable {R : Sheaf J RingCat.{r}}
  [∀ X : C, HasSheafify (J.over X) AddCommGrpCat.{r}]
  [∀ X : C, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{r}]

/-- A sheaf of modules with presentations on a family of objects that covers the site is
quasi-coherent on the site. -/
public theorem QuasicoherentData.isQuasicoherentOnSite {M : SheafOfModules.{r} R}
    (q : M.QuasicoherentData.{u}) : M.IsQuasicoherentOnSite :=
  (DCAG.SheafOfModules.isQuasicoherentOnSite_iff_exists_cover_hasGlobalPresentation M).2
    ⟨q.I, q.X, q.coversTop, fun i => (q.presentation i).hasGlobalPresentation⟩

/-- A sheaf of modules that is quasi-coherent in Mathlib's sense is quasi-coherent on the site. -/
public theorem isQuasicoherentOnSite_of_isQuasicoherent (M : SheafOfModules.{r} R)
    [M.IsQuasicoherent] : M.IsQuasicoherentOnSite :=
  QuasicoherentData.isQuasicoherentOnSite
    (IsQuasicoherent.nonempty_quasicoherentData (M := M)).some

end Quasicoherent

universe t m

section Exactness

/-- The lift of abelian sheaves to a larger universe preserves finite limits. -/
public theorem preservesLimitsOfShape_sheafCompose_uliftFunctor
    [HasWeakSheafify J AddCommGrpCat.{max t m}]
    (K : Type) [SmallCategory K] [FinCategory K] :
    PreservesLimitsOfShape K (sheafCompose J AddCommGrpCat.uliftFunctor.{t, m}) := by
  have e : sheafCompose J AddCommGrpCat.uliftFunctor.{t, m} ⋙
      sheafToPresheaf J AddCommGrpCat.{max t m} ≅
      sheafToPresheaf J AddCommGrpCat.{m} ⋙
        (Functor.whiskeringRight Cᵒᵖ AddCommGrpCat.{m} AddCommGrpCat.{max t m}).obj
          AddCommGrpCat.uliftFunctor.{t, m} :=
    NatIso.ofComponents (fun _ => Iso.refl _) (by cat_disch)
  have h : PreservesLimitsOfShape K
      (sheafCompose J AddCommGrpCat.uliftFunctor.{t, m} ⋙
        sheafToPresheaf J AddCommGrpCat.{max t m}) :=
    preservesLimitsOfShape_of_natIso e.symm
  have : ReflectsLimitsOfShape K (sheafToPresheaf J AddCommGrpCat.{max t m}) := inferInstance
  exact preservesLimitsOfShape_of_reflects_of_preserves _
    (sheafToPresheaf J AddCommGrpCat.{max t m})

/-- The lift of sheaves of modules to a larger universe preserves finite limits. -/
public theorem preservesFiniteLimits_uliftForPresentationFunctor (R : Sheaf J RingCat.{r})
    [HasSheafify J AddCommGrpCat.{r}] [J.WEqualsLocallyBijective AddCommGrpCat.{r}] :
    PreservesFiniteLimits (uliftForPresentationFunctor.{u, v, r, r, max u v r} (R := R)) := by
  have : HasSheafify J AddCommGrpCat.{max u v r} :=
    GrothendieckTopology.hasSheafify_addCommGrpCat.{max u v r} _
  have : J.WEqualsLocallyBijective AddCommGrpCat.{max u v r} :=
    AlgebraicGeometry.SheafOfModules.wEqualsLocallyBijective_addCommGrpCat.{max u v r} _
  constructor
  intro K _ _
  have hc : PreservesLimitsOfShape K
      (sheafCompose J AddCommGrpCat.uliftFunctor.{max u v r, r}) :=
    preservesLimitsOfShape_sheafCompose_uliftFunctor K
  have h2 : PreservesLimitsOfShape K
      ((uliftForPresentationFunctor (R := R) :
          SheafOfModules.{r} R ⥤ SheafOfModules.{max u v r} R) ⋙ toSheaf.{max u v r} R) :=
    preservesLimitsOfShape_of_natIso
      (uliftForPresentationFunctorCompToSheafIso R :
        (uliftForPresentationFunctor (R := R) :
            SheafOfModules.{r} R ⥤ SheafOfModules.{max u v r} R) ⋙
          toSheaf.{max u v r} R ≅ _).symm
  have : ReflectsLimitsOfShape K (toSheaf.{max u v r} R) :=
    reflectsLimitsOfShape_of_reflectsIsomorphisms
  exact preservesLimitsOfShape_of_reflects_of_preserves _ (toSheaf.{max u v r} R)

end Exactness

section Descend

variable {R : Sheaf J RingCat.{r}}

/-- The morphism of sheaves of modules of a morphism between their lifts. -/
public noncomputable def uliftForPresentationMapDown {M N : SheafOfModules.{m} R}
    (g : uliftForPresentation.{u, v, r, m, t} M ⟶ uliftForPresentation.{u, v, r, m, t} N) :
    M ⟶ N where
  val :=
    { app := fun X ↦ ModuleCat.ofHom
        { toFun := fun x ↦ (g.val.app X (ULift.up x)).down
          map_add' := fun x y ↦ congrArg ULift.down
            (map_add (g.val.app X).hom (ULift.up x) (ULift.up y))
          map_smul' := fun a x ↦ congrArg ULift.down
            (map_smul (g.val.app X).hom a (ULift.up x)) }
      naturality := fun {X Y} f ↦ by
        ext x
        exact congrArg ULift.down
          (PresheafOfModules.naturality_apply g.val f (ULift.up x)) }

/-- The lift of `uliftForPresentationMapDown φ` is `φ`. -/
public theorem uliftForPresentationMap_down {M N : SheafOfModules.{m} R}
    (g : uliftForPresentation.{u, v, r, m, t} M ⟶ uliftForPresentation.{u, v, r, m, t} N) :
    uliftForPresentationMap.{u, v, r, m, t} (uliftForPresentationMapDown g) = g := by
  ext X x
  exact ULift.ext rfl

/-- The lift to a larger universe is injective on morphisms. -/
public theorem uliftForPresentationMap_injective {M N : SheafOfModules.{m} R} {f g : M ⟶ N}
    (h : uliftForPresentationMap.{u, v, r, m, t} f =
      uliftForPresentationMap.{u, v, r, m, t} g) : f = g := by
  ext X x
  exact congrArg ULift.down
    (congrArg (fun k : uliftForPresentation.{u, v, r, m, t} M ⟶ _ ↦ k.val.app X (ULift.up x)) h)

/-- The lift of the zero morphism is zero. -/
public theorem uliftForPresentationMap_zero (M N : SheafOfModules.{m} R) :
    uliftForPresentationMap.{u, v, r, m, t} (0 : M ⟶ N) = 0 := by
  ext X x
  exact ULift.ext rfl

/-- The lift of sheaves of modules to a larger universe is full. -/
public instance full_uliftForPresentationFunctor (R : Sheaf J RingCat.{r}) :
    (uliftForPresentationFunctor.{u, v, r, m, t} (R := R)).Full where
  map_surjective g := ⟨uliftForPresentationMapDown g, uliftForPresentationMap_down g⟩

/-- The lift of sheaves of modules to a larger universe is faithful. -/
public instance faithful_uliftForPresentationFunctor (R : Sheaf J RingCat.{r}) :
    (uliftForPresentationFunctor.{u, v, r, m, t} (R := R)).Faithful where
  map_injective h := uliftForPresentationMap_injective h

/-- The global sections of a sheaf of modules are small if `UnivLE.{max u v r, r}` holds. -/
public theorem small_sections_of_univLE [UnivLE.{max u v r, r}] (N : SheafOfModules.{r} R) :
    Small.{r} N.sections :=
  Small.trans_univLE.{max u v r, r} _

variable [HasSheafify J AddCommGrpCat.{r}] [J.WEqualsLocallyBijective AddCommGrpCat.{r}]

/-- A family of morphisms from the structure sheaf to `M` factors through a morphism from a free
sheaf of modules, and the family maps onto its basis. -/
private theorem exists_free_hom_of_sections (M : SheafOfModules.{r} R) [Small.{r} M.sections]
    {ι : Type*} (g : ι → (unit R ⟶ M)) :
    ∃ (A : Type r) (idx : ι → A) (π : free (R := R) A ⟶ M),
      Function.Surjective idx ∧ ∀ i, ιFree (idx i) ≫ π = g i := by
  set idx : ι → Shrink.{r} M.sections := fun i ↦ equivShrink _ (M.unitHomEquiv (g i)) with hidx
  refine ⟨Set.range idx, fun i ↦ ⟨idx i, i, rfl⟩,
    M.freeHomEquiv.symm fun s ↦ (equivShrink M.sections).symm s.1, ?_, fun i ↦ ?_⟩
  · rintro ⟨_, i, rfl⟩
    exact ⟨i, rfl⟩
  · rw [← unitHomEquiv_symm_freeHomEquiv_apply, Equiv.apply_symm_apply]
    simp [hidx]

/-- A surjection `idx : I → A` gives a split epimorphism from a coproduct of lifts of the structure
sheaf, indexed by `I`, to the lift of the free sheaf of modules on `A`. -/
private theorem exists_section_of_surjective {I : Type*} {P : SheafOfModules.{max u v r} R}
    {ι : ∀ _ : I, uliftForPresentation.{u, v, r, r, max u v r} (unit R) ⟶ P}
    (hP : IsColimit (Cofan.mk P ι)) {A : Type r} {idx : I → A} (hidx : Function.Surjective idx) :
    ∃ (d : P ⟶ uliftForPresentation.{u, v, r, r, max u v r} (free (R := R) A))
      (j : uliftForPresentation.{u, v, r, r, max u v r} (free (R := R) A) ⟶ P),
      j ≫ d = 𝟙 _ ∧ ∀ i, ι i ≫ d =
        uliftForPresentationMap.{u, v, r, r, max u v r} (ιFree (R := R) (idx i)) := by
  have := preservesColimitsOfSize_uliftForPresentationFunctor' R
  have hA : IsColimit (Cofan.mk (uliftForPresentation.{u, v, r, r, max u v r} (free (R := R) A))
      fun s : A ↦ uliftForPresentationMap.{u, v, r, r, max u v r} (ιFree s)) :=
    (Cofan.isColimitMapCoconeEquiv
        (uliftForPresentationFunctor.{u, v, r, r, max u v r} (R := R)) _
        (Cofan.mk (free (R := R) A) ιFree)).toFun
      (isColimitOfPreserves _ (isColimitFreeCofan A))
  let d := Cofan.IsColimit.desc hP
    fun i ↦ uliftForPresentationMap.{u, v, r, r, max u v r} (ιFree (R := R) (idx i))
  have hd (i : I) : ι i ≫ d =
      uliftForPresentationMap.{u, v, r, r, max u v r} (ιFree (R := R) (idx i)) :=
    Cofan.IsColimit.fac hP _ i
  let j := Cofan.IsColimit.desc hA fun s ↦ ι (Function.surjInv hidx s)
  have hj (s : A) : uliftForPresentationMap.{u, v, r, r, max u v r} (ιFree s) ≫ j =
      ι (Function.surjInv hidx s) :=
    Cofan.IsColimit.fac hA _ s
  refine ⟨d, j, Cofan.IsColimit.hom_ext hA _ _ fun s ↦ ?_, hd⟩
  rw [Limits.cofan_mk_inj, ← Category.assoc, hj s, hd, Function.surjInv_eq hidx]
  exact (Category.comp_id _).symm

/-- Let `b` be the cokernel of `a`, let `d` have the section `j`, and let `d ≫ p = b` and
`ε ≫ α = a ≫ d`. If `α ≫ p = 0`, then `p` is the cokernel of `α`. -/
private noncomputable def isColimitCokernelCoforkOfSection {D : Type*} [Category D]
    [HasZeroMorphisms D] {P Q A T X : D} {a : Q ⟶ P} {b : P ⟶ X} {hab : a ≫ b = 0}
    (hb : IsColimit (CokernelCofork.ofπ b hab)) {d : P ⟶ A} {j : A ⟶ P} (hjd : j ≫ d = 𝟙 A)
    {p : A ⟶ X} (hdp : d ≫ p = b) {ε : Q ⟶ T} {α : T ⟶ A} (hε : ε ≫ α = a ≫ d)
    (hα : α ≫ p = 0) : IsColimit (CokernelCofork.ofπ p hα) :=
  have : Epi b := Cofork.IsColimit.epi hb
  have : Epi p := epi_of_epi_fac hdp
  CokernelCofork.IsColimit.ofπ' p hα fun {Z} z hz ↦
    have h0 : a ≫ d ≫ z = 0 := by
      rw [← Category.assoc, ← hε, Category.assoc, hz, comp_zero]
    let m := CokernelCofork.IsColimit.desc' hb (d ≫ z) h0
    have hm : b ≫ m.1 = d ≫ z := m.2
    ⟨m.1, by
      calc
        p ≫ m.1 = j ≫ (d ≫ p) ≫ m.1 := by
          rw [Category.assoc, ← Category.assoc j, hjd, Category.id_comp]
        _ = z := by rw [hdp, hm, ← Category.assoc, hjd, Category.id_comp]⟩

/-- A morphism of sheaves of modules is a cokernel if its lift to a larger universe is one. -/
private noncomputable def isColimitCokernelCoforkOfUlift {S A M : SheafOfModules.{r} R}
    {α : S ⟶ A} {p : A ⟶ M} (hα : α ≫ p = 0)
    {hα' : uliftForPresentationMap.{u, v, r, r, max u v r} α ≫
      uliftForPresentationMap.{u, v, r, r, max u v r} p = 0}
    (h : IsColimit (CokernelCofork.ofπ (uliftForPresentationMap.{u, v, r, r, max u v r} p) hα')) :
    IsColimit (CokernelCofork.ofπ p hα) :=
  have : Epi (uliftForPresentationMap.{u, v, r, r, max u v r} p) := Cofork.IsColimit.epi h
  have : Epi p := ⟨fun {_} f g hfg ↦ uliftForPresentationMap_injective
    ((cancel_epi (uliftForPresentationMap.{u, v, r, r, max u v r} p)).mp (by
      rw [← uliftForPresentationMap_comp, ← uliftForPresentationMap_comp, hfg]))⟩
  CokernelCofork.IsColimit.ofπ' p hα fun {Z} z hz ↦
    have h0 : uliftForPresentationMap.{u, v, r, r, max u v r} α ≫
        uliftForPresentationMap.{u, v, r, r, max u v r} z = 0 := by
      rw [← uliftForPresentationMap_comp, hz, uliftForPresentationMap_zero]
    let m := CokernelCofork.IsColimit.desc' h _ h0
    have hm : uliftForPresentationMap.{u, v, r, r, max u v r} p ≫ m.1 =
        uliftForPresentationMap.{u, v, r, r, max u v r} z := m.2
    ⟨uliftForPresentationMapDown m.1, uliftForPresentationMap_injective (by
      rw [uliftForPresentationMap_comp, uliftForPresentationMap_down, hm])⟩

/-- Let the lift of `M` to a larger universe be the cokernel of a morphism between coproducts of
lifts of the structure sheaf, indexed by `K` and `I`. If the global sections of sheaves of modules
are small, then `M` has a presentation such that `I` maps onto its generators and `K` onto its
relations. -/
public theorem exists_presentation_of_small_sections
    [∀ N : SheafOfModules.{r} R, Small.{r} N.sections] {M : SheafOfModules.{r} R}
    {I K : Type*} {P Q : SheafOfModules.{max u v r} R}
    {ι : ∀ _ : I, uliftForPresentation.{u, v, r, r, max u v r} (unit R) ⟶ P}
    {κ : ∀ _ : K, uliftForPresentation.{u, v, r, r, max u v r} (unit R) ⟶ Q}
    (hP : IsColimit (Cofan.mk P ι)) (hQ : IsColimit (Cofan.mk Q κ)) {a : Q ⟶ P}
    {b : P ⟶ uliftForPresentation.{u, v, r, r, max u v r} M} {hab : a ≫ b = 0}
    (hb : IsColimit (CokernelCofork.ofπ b hab)) :
    ∃ (p : M.Presentation) (f : I → p.generators.I) (g : K → p.relations.I),
      Function.Surjective f ∧ Function.Surjective g := by
  obtain ⟨A, idx, π, hidx, hπ⟩ :=
    exists_free_hom_of_sections M fun i ↦ uliftForPresentationMapDown (ι i ≫ b)
  obtain ⟨d, j, hjd, hd⟩ := exists_section_of_surjective hP hidx
  have hdb : d ≫ uliftForPresentationMap.{u, v, r, r, max u v r} π = b := by
    refine Cofan.IsColimit.hom_ext hP _ _ fun i ↦ ?_
    rw [Limits.cofan_mk_inj, ← Category.assoc, hd, ← uliftForPresentationMap_comp, hπ,
      uliftForPresentationMap_down]
  let s (k : K) := uliftForPresentationMapDown (κ k ≫ a ≫ d)
  have hs (k : K) : s k ≫ π = 0 := uliftForPresentationMap_injective (by
    rw [uliftForPresentationMap_comp, uliftForPresentationMap_down, uliftForPresentationMap_zero,
      Category.assoc, Category.assoc, hdb, hab, comp_zero])
  obtain ⟨T, idx', π₁, hidx', hπ₁⟩ := exists_free_hom_of_sections (kernel π)
    fun k ↦ kernel.lift π (s k) (hs k)
  obtain ⟨ε, -, -, hε⟩ := exists_section_of_surjective hQ hidx'
  have hα : (π₁ ≫ kernel.ι π) ≫ π = 0 := by rw [Category.assoc, kernel.condition, comp_zero]
  have hεα : ε ≫ uliftForPresentationMap.{u, v, r, r, max u v r} (π₁ ≫ kernel.ι π) =
      a ≫ d := by
    refine Cofan.IsColimit.hom_ext hQ _ _ fun k ↦ ?_
    rw [Limits.cofan_mk_inj, ← Category.assoc, hε, ← uliftForPresentationMap_comp,
      ← Category.assoc (ιFree _), hπ₁, kernel.lift_ι, uliftForPresentationMap_down]
  exact ⟨presentationOfIsCokernelFree _ π hα (isColimitCokernelCoforkOfUlift hα
    (isColimitCokernelCoforkOfSection hb hjd hdb hεα (by
      rw [← uliftForPresentationMap_comp, hα, uliftForPresentationMap_zero]))),
    idx, idx', hidx, hidx'⟩

/-- A sheaf of modules with a global presentation has a `SheafOfModules.Presentation`, if the global
sections of sheaves of modules are small. -/
public theorem HasGlobalPresentation.nonempty_presentation_of_small_sections
    [∀ N : SheafOfModules.{r} R, Small.{r} N.sections]
    {M : SheafOfModules.{r} R} (h : M.HasGlobalPresentation) : Nonempty M.Presentation := by
  obtain ⟨I, K, P, Q, ι, κ, ⟨hP⟩, ⟨hQ⟩, a, b, hab, ⟨hb⟩⟩ := h
  exact ⟨(exists_presentation_of_small_sections hP hQ hb).choose⟩

end Descend

section Equivalence

variable {R : Sheaf J RingCat.{r}}
  [∀ X : C, HasSheafify (J.over X) AddCommGrpCat.{r}]
  [∀ X : C, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{r}]

/-- A sheaf of modules that is quasi-coherent on the site has quasi-coherent data in Mathlib's
sense, if the site is small relative to the modules. -/
public theorem IsQuasicoherentOnSite.nonempty_quasicoherentData [UnivLE.{max u v r, r}]
    {M : SheafOfModules.{r} R} (h : M.IsQuasicoherentOnSite) :
    Nonempty M.QuasicoherentData.{u} := by
  obtain ⟨I, X, hX, hP⟩ :=
    (DCAG.SheafOfModules.isQuasicoherentOnSite_iff_exists_cover_hasGlobalPresentation M).1 h
  refine ⟨{ I := I, X := X, coversTop := hX, presentation := fun i => ?_ }⟩
  have : ∀ N : SheafOfModules.{r} (R.over (X i)), Small.{r} N.sections :=
    fun N => small_sections_of_univLE N
  exact (hP i).nonempty_presentation_of_small_sections.some

/-- A sheaf of modules that is quasi-coherent on the site is quasi-coherent in Mathlib's sense, if
the site is small relative to the modules. -/
public theorem IsQuasicoherentOnSite.isQuasicoherent [UnivLE.{max u v r, r}]
    {M : SheafOfModules.{r} R} (h : M.IsQuasicoherentOnSite) : M.IsQuasicoherent :=
  (IsQuasicoherentOnSite.nonempty_quasicoherentData h).some.isQuasicoherent

/-- A sheaf of modules is quasi-coherent in Mathlib's sense if and only if it is quasi-coherent on
the site, if the site is small relative to the modules. -/
public theorem isQuasicoherent_iff_isQuasicoherentOnSite [UnivLE.{max u v r, r}]
    (M : SheafOfModules.{r} R) : M.IsQuasicoherent ↔ M.IsQuasicoherentOnSite :=
  ⟨fun _ => isQuasicoherentOnSite_of_isQuasicoherent M, fun h => h.isQuasicoherent⟩

end Equivalence

end SheafOfModules

end
