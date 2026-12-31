/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Divisors/MeromorphicSectionsConstant.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.AlgebraicGeometry.OrderOfVanishing
public import Mathlib.CategoryTheory.EffectiveEpi.Comp
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Images
public import Mathlib.CategoryTheory.Monoidal.Tor
public import Mathlib.Topology.Sheaves.LocallySurjective
public import Preliminaries.Categories.Abelian.Projective.ResolutionLift
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FlatShortExactSequence
public import Preliminaries.SheavesOfModules.Divisors.AssociatedPoints.Support
public import Preliminaries.SheavesOfModules.Flat.TensorPreservesMono
public import SchemeTheory.ChowHomologyAndChernClasses.Modules.StalkBasis
public import SchemeTheory.Divisors.AssociatedPoints.Quasicoherent
public import SchemeTheory.Divisors.ConstantGenericStalk
public import SchemeTheory.Divisors.GenericPointSheaf.Sections
public import SchemeTheory.Divisors.Meromorphic.ConstantOnIntegral
public import SchemeTheory.Divisors.MeromorphicGenericPointDecomposition.Globalization
public import SchemeTheory.Divisors.NoEmbeddedPoints
public import SchemeTheory.PropertiesOfSchemes.AlgebraicGeometry.Properties.Noetherian

/-!
# Meromorphic sections on an integral scheme are constant

Let `X` be an integral scheme with function field `R(X)` and let `F` be a quasi-coherent sheaf of
`𝒪_X`-modules. The sheaf `K_X(F)` of meromorphic sections of `F` is the constant sheaf on the stalk
of `F` at the generic point, as a sheaf of modules over the constant sheaf `K_X` on `R(X)`. The
image of a section of `F` is the constant section of its germ at the generic point.

## Main results

* `AlgebraicGeometry.nonempty_meromorphicSectionSheafIsoConstant`
* `AlgebraicGeometry.meromorphicSectionSheafIsoConstant`
* `AlgebraicGeometry.constantGenericStalkModuleSection_add`: the constant-section map of the
  constant generic-stalk module sheaf is additive: the constant section of a sum is the sum of the
  constant sections
* `AlgebraicGeometry.constantGenericStalkModuleSection_smul`
* `AlgebraicGeometry.constantGenericStalkModuleSection_bijective`: on an integral scheme, the
  constant-section map of the constant generic-stalk module sheaf is bijective over every open set
  containing the generic point
* `AlgebraicGeometry.constantGenericStalkModuleSheaf_restriction_injective`: the restriction maps of
  the constant generic-stalk module sheaf between open sets containing the generic point are
  injective
* `TopologicalSpace.Opens.eq_bot_of_genericPoint_notMem`: an open set of an irreducible quasi-sober
  space that does not contain the generic point is empty
* `CategoryTheory.SheafOfModules.subsingleton_obj_bot`: a sheaf of modules on a topological space
  has only one section over the empty open set

## References

* [Stacks Project, Tag 01X5](https://stacks.math.columbia.edu/tag/01X5)
* [Stacks Project, Tag 01X4](https://stacks.math.columbia.edu/tag/01X4)
* [Stacks Project, Tag 02OW](https://stacks.math.columbia.edu/tag/02OW)
* [Stacks Project, Tag 03CZ](https://stacks.math.columbia.edu/tag/03CZ)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open DCAG.AlgebraicGeometry.GenericPointDecomposition
  (genericPointStalkModuleOf meromorphicSections)

universe u

namespace TopologicalSpace.Opens

/-- An open set of an irreducible quasi-sober space that does not contain the generic point is
empty. -/
theorem eq_bot_of_genericPoint_notMem {Y : Type*} [TopologicalSpace Y] [IrreducibleSpace Y]
    [QuasiSober Y] {U : Opens Y} (hU : genericPoint Y ∉ U) : U = ⊥ :=
  bot_unique fun x hx => absurd ((genericPoint_specializes x).mem_open U.isOpen hx) hU

end TopologicalSpace.Opens

namespace CategoryTheory.SheafOfModules

/-- A sheaf of modules on a topological space has only one section over the empty open set. -/
theorem subsingleton_obj_bot {Y : TopCat.{u}} (R : TopCat.Sheaf RingCat.{u} Y)
    (N : SheafOfModules.{u} R) : Subsingleton (N.val.obj (op (⊥ : Opens Y))) := by
  let S : TopCat.Sheaf AddCommGrpCat.{u} Y := ⟨N.val.presheaf, N.isSheaf⟩
  have h := TopCat.Sheaf.isTerminalOfEmpty S
  exact ⟨fun a b =>
    ((Types.isTerminalEquivUnique _ (h.isTerminalObj (forget AddCommGrpCat))).uniq a).trans
      ((Types.isTerminalEquivUnique _ (h.isTerminalObj (forget AddCommGrpCat))).uniq b).symm⟩

end CategoryTheory.SheafOfModules

namespace AlgebraicGeometry

variable (X : Scheme.{u}) [IsIntegral X] (F : X.Modules)

private abbrev constFF : (Opens X)ᵒᵖ ⥤ CommRingCat.{u} :=
  (Functor.const (Opens X)ᵒᵖ).obj X.functionField

private abbrev constFFSheaf := constantSheafOnSpace X CommRingCat.{u} X.functionField

private abbrev constFFUnit : constFF X ⟶ (constFFSheaf X).obj :=
  toSheafify (Opens.grothendieckTopology X) (constFF X)

private abbrev constFFRingSheaf :=
  DCAG.Sheaves.Differentials.ringSheaf (C := Opens X)
    (J := Opens.grothendieckTopology X) (constFFSheaf X)

private abbrev constFFRingUnit :
    DCAG.PresheafOfModules.ChangeOfRings.ringPresheaf (constFF X) ⟶ (constFFRingSheaf X).obj :=
  Functor.whiskerRight (constFFUnit X) (forget₂ CommRingCat.{u} RingCat.{u})

private abbrev genericStalkPresheaf :
    PresheafOfModules.{u} (DCAG.PresheafOfModules.ChangeOfRings.ringPresheaf (constFF X)) :=
  letI : Module X.functionField (F.presheaf.stalk (genericPoint X)) :=
    PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
      (R := X.presheaf) F.val (genericPoint X)
  DCAG.AssociatedSheaf.constantModulePresheaf X.toRingedSpace
    (ModuleCat.of X.functionField (F.presheaf.stalk (genericPoint X)))

private abbrev genericStalkTensorPresheaf :=
  (DCAG.PresheafOfModules.ChangeOfRings.changeOfRings (constFFUnit X)).obj
    (genericStalkPresheaf X F)

private abbrev genericStalkTmulOne :
    genericStalkPresheaf X F ⟶
      (DCAG.PresheafOfModules.ChangeOfRings.restrictScalars (constFFUnit X)).obj
        (genericStalkTensorPresheaf X F) :=
  (DCAG.PresheafOfModules.ChangeOfRings.changeOfRingsAdjunction (constFFUnit X)).unit.app
    (genericStalkPresheaf X F)

private abbrev genericStalkSheafifyUnit :=
  (PresheafOfModules.sheafificationAdjunction (𝟙 (constFFRingSheaf X).obj)).unit.app
    (genericStalkTensorPresheaf X F)

private lemma cgsSection_eq (U : X.Opens) (m : (genericStalkPresheaf X F).obj (op U)) :
    constantGenericStalkModuleSection X F U m =
      (genericStalkSheafifyUnit X F).app (op U) ((genericStalkTmulOne X F).app (op U) m) :=
  congrArg ((genericStalkSheafifyUnit X F).app (op U))
    (DCAG.PresheafOfModules.ChangeOfRings.changeOfRingsAdjunction_unit_app_apply (constFFUnit X)
      (genericStalkPresheaf X F) (op U) m).symm

private lemma constantSection_add (U : X.Opens) (m n : (genericStalkPresheaf X F).obj (op U)) :
    constantGenericStalkModuleSection X F U (m + n) =
      constantGenericStalkModuleSection X F U m + constantGenericStalkModuleSection X F U n := by
  rw [cgsSection_eq, cgsSection_eq, cgsSection_eq]
  exact (congrArg _ (map_add _ m n)).trans (map_add _ _ _)

private lemma constantSection_smul (U : X.Opens)
    (r : (DCAG.PresheafOfModules.ChangeOfRings.ringPresheaf (constFF X)).obj (op U))
    (m : (genericStalkPresheaf X F).obj (op U)) :
    constantGenericStalkModuleSection X F U (r • m) =
      (constFFRingUnit X).app (op U) r • constantGenericStalkModuleSection X F U m := by
  rw [cgsSection_eq, cgsSection_eq]
  refine (congrArg _ (map_smul _ r m)).trans ?_
  exact map_smul (ConcreteCategory.hom ((genericStalkSheafifyUnit X F).app (op U)))
    ((constFFRingUnit X).app (op U) r) _

/-- The constant-section map of the constant generic-stalk module sheaf is additive: the
constant section of a sum is the sum of the constant sections. -/
theorem constantGenericStalkModuleSection_add (U : X.Opens)
    (m n : F.presheaf.stalk (genericPoint X)) :
    constantGenericStalkModuleSection X F U (m + n) =
      constantGenericStalkModuleSection X F U m +
        constantGenericStalkModuleSection X F U n :=
  constantSection_add X F U m n

/-- The constant-section map of the constant generic-stalk module sheaf is semilinear over the
function field: scaling an element of the generic stalk by `r` scales its constant section over
`U` by any section `a` of the constant sheaf on the function field that is itself the constant
section of `r`. -/
theorem constantGenericStalkModuleSection_smul (U : X.Opens) (r : X.functionField)
    (a : (DCAG.Sheaves.Differentials.ringSheaf (C := Opens X)
        (J := Opens.grothendieckTopology X)
        (constantSheafOnSpace X CommRingCat.{u} X.functionField)).obj.obj (op U))
    (ha : a = (toSheafify (Opens.grothendieckTopology X)
      ((Functor.const (Opens X)ᵒᵖ).obj X.functionField)).app (op U) r)
    (m : F.presheaf.stalk (genericPoint X)) :
    constantGenericStalkModuleSection X F U (r • m) =
      a • constantGenericStalkModuleSection X F U m := by
  subst ha
  exact constantSection_smul X F U r m

/-- The constant sections of the constant generic-stalk module sheaf are compatible with
restriction: the constant section of `m` over `V` is the restriction of the constant section of
`m` over any larger open set. -/
theorem constantGenericStalkModuleSection_naturality {U V : X.Opens} (i : V ⟶ U)
    (m : F.presheaf.stalk (genericPoint X)) :
    constantGenericStalkModuleSection X F V m =
      (constantGenericStalkModuleSheaf X F).val.map i.op
        (constantGenericStalkModuleSection X F U m) := by
  have h2 : (genericStalkTmulOne X F).app (op V) m =
      (genericStalkTensorPresheaf X F).map i.op ((genericStalkTmulOne X F).app (op U) m) :=
    PresheafOfModules.naturality_apply (genericStalkTmulOne X F) i.op m
  have h1 : (genericStalkSheafifyUnit X F).app (op V)
        ((genericStalkTensorPresheaf X F).map i.op ((genericStalkTmulOne X F).app (op U) m)) =
      (constantGenericStalkModuleSheaf X F).val.map i.op
        ((genericStalkSheafifyUnit X F).app (op U)
          ((genericStalkTmulOne X F).app (op U) m)) :=
    PresheafOfModules.naturality_apply (genericStalkSheafifyUnit X F) i.op _
  exact (cgsSection_eq X F V m).trans ((congrArg _ h2).trans
    (h1.trans (congrArg _ (cgsSection_eq X F U m).symm)))

private lemma constFFUnit_app_bijective (U : X.Opens) (hU : genericPoint X ∈ U) :
    Function.Bijective ((constFFUnit X).app (op U)) :=
  (constantSheafOnSpaceSectionRingEquiv X X.functionField U ⟨⟨genericPoint X, hU⟩⟩).bijective

/-! ### Sections of a sheaf that is generically constant -/

private lemma mem_of_mem_generic {V : X.Opens} {x : X} (hx : x ∈ V) : genericPoint X ∈ V :=
  ((genericPoint_spec X).mem_open_set_iff V.isOpen).mpr ⟨x, trivial, hx⟩

private lemma stalkFunctor_map_bijective_of_generic
    {P Q : TopCat.Presheaf AddCommGrpCat.{u} X} (f : P ⟶ Q)
    (hf : ∀ V : X.Opens, genericPoint X ∈ V → Function.Bijective (f.app (op V)))
    (x : X) : Function.Bijective ((TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map f) := by
  constructor
  · intro a b hab
    obtain ⟨V, hV, a, rfl⟩ := P.exists_germ_eq a
    obtain ⟨W, hW, b, rfl⟩ := P.exists_germ_eq b
    rw [TopCat.Presheaf.stalkFunctor_map_germ_apply,
      TopCat.Presheaf.stalkFunctor_map_germ_apply] at hab
    obtain ⟨T, hT, iV, iW, hiVW⟩ := Q.germ_eq x hV hW _ _ hab
    have hn (R : X.Opens) (k : T ⟶ R) (a : P.obj (op R)) :
        Q.map k.op (f.app (op R) a) = f.app (op T) (P.map k.op a) :=
      (CategoryTheory.congr_fun (f.naturality k.op) a).symm
    rw [hn, hn] at hiVW
    have he := (hf T (mem_of_mem_generic X hT)).1 hiVW
    rw [← P.germ_res_apply iV x hT a, ← P.germ_res_apply iW x hT b, he]
  · intro a
    obtain ⟨V, hV, a, rfl⟩ := Q.exists_germ_eq a
    obtain ⟨b, rfl⟩ := (hf V (mem_of_mem_generic X hV)).2 a
    exact ⟨P.germ V x hV b, TopCat.Presheaf.stalkFunctor_map_germ_apply _ _ _ _ _⟩

omit [IsIntegral X] in
/-- Every element of a stalk of a constant presheaf is the germ of a global section. -/
private lemma exists_germ_top_const (A : AddCommGrpCat.{u}) {x : X}
    (z : TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) ((Functor.const (Opens X)ᵒᵖ).obj A) x) :
    ∃ a : A, TopCat.Presheaf.germ (C := AddCommGrpCat.{u}) ((Functor.const (Opens X)ᵒᵖ).obj A)
      ⊤ x trivial a = z := by
  obtain ⟨V, hV, a, rfl⟩ := TopCat.Presheaf.exists_germ_eq _ z
  exact ⟨a, (TopCat.Presheaf.germ_res_apply ((Functor.const (Opens X)ᵒᵖ).obj A)
    (homOfLE le_top : V ⟶ ⊤) x hV a).symm⟩

omit [IsIntegral X] in
/-- Two elements of `A` with the same germ in the constant presheaf `A` are equal. -/
private lemma eq_of_germ_top_const_eq (A : AddCommGrpCat.{u}) {x : X} {a b : A}
    (h : TopCat.Presheaf.germ (C := AddCommGrpCat.{u}) ((Functor.const (Opens X)ᵒᵖ).obj A)
      ⊤ x trivial a =
        TopCat.Presheaf.germ (C := AddCommGrpCat.{u}) ((Functor.const (Opens X)ᵒᵖ).obj A)
          ⊤ x trivial b) : a = b := by
  obtain ⟨W, _, _, _, hW⟩ := TopCat.Presheaf.germ_eq (C := AddCommGrpCat.{u})
    ((Functor.const (Opens X)ᵒᵖ).obj A) x (U := ⊤) (V := ⊤) trivial trivial a b h
  exact hW

/-- On an integral scheme, if a morphism from a constant presheaf `A` to a sheaf `S` is bijective
on every stalk, then the germ map of `S` at the generic point is injective. -/
private lemma germ_genericPoint_injective {A : AddCommGrpCat.{u}}
    {S : TopCat.Presheaf AddCommGrpCat.{u} X} (hS : S.IsSheaf)
    (α : (Functor.const (Opens X)ᵒᵖ).obj A ⟶ S)
    (hα : ∀ x : X, Function.Bijective ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map α))
    (U : X.Opens) (hU : genericPoint X ∈ U) :
    Function.Injective (S.germ U (genericPoint X) hU) := by
  intro s t hst
  refine TopCat.Presheaf.section_ext ⟨S, hS⟩ U s t fun x hx => ?_
  have hspec : genericPoint X ⤳ x := genericPoint_specializes x
  have hgerm (r : S.obj (op U)) :
      S.stalkSpecializes hspec (S.germ U x hx r) = S.germ U (genericPoint X) hU r :=
    ConcreteCategory.congr_hom (S.germ_stalkSpecializes hx hspec) r
  have hconst (a : A) : S.stalkSpecializes hspec
        ((TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map α
          (TopCat.Presheaf.germ (C := AddCommGrpCat.{u}) ((Functor.const (Opens X)ᵒᵖ).obj A) ⊤ x
            trivial a)) =
      (TopCat.Presheaf.stalkFunctor AddCommGrpCat (genericPoint X)).map α
        (TopCat.Presheaf.germ (C := AddCommGrpCat.{u}) ((Functor.const (Opens X)ᵒᵖ).obj A) ⊤
          (genericPoint X) trivial a) :=
    (congrArg _ (TopCat.Presheaf.stalkFunctor_map_germ_apply ⊤ x trivial α a)).trans
      ((ConcreteCategory.congr_hom (S.germ_stalkSpecializes (U := ⊤) trivial hspec) _).trans
        (TopCat.Presheaf.stalkFunctor_map_germ_apply ⊤ (genericPoint X) trivial α a).symm)
  obtain ⟨z, hz⟩ := (hα x).2 (S.germ U x hx s)
  obtain ⟨w, hw⟩ := (hα x).2 (S.germ U x hx t)
  obtain ⟨a, rfl⟩ := exists_germ_top_const X A z
  obtain ⟨b, rfl⟩ := exists_germ_top_const X A w
  have hab := (hα (genericPoint X)).1 (((hconst a).symm.trans (congrArg _ hz)).trans
    (((hgerm s).trans (hst.trans (hgerm t).symm)).trans ((congrArg _ hw).symm.trans (hconst b))))
  exact hz.symm.trans ((congrArg _ (congrArg _ (eq_of_germ_top_const_eq X A hab))).trans hw)

/-- On an integral scheme, a morphism from a constant presheaf of abelian groups to a sheaf
which is an isomorphism on every stalk is bijective on sections over an open set containing the
generic point. -/
private lemma bijective_app_of_isIso_stalkFunctor
    (A : AddCommGrpCat.{u}) (S : TopCat.Presheaf AddCommGrpCat.{u} X) (hS : S.IsSheaf)
    (α : (Functor.const (Opens X)ᵒᵖ).obj A ⟶ S)
    (hα : ∀ x : X, Function.Bijective ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map α))
    (U : X.Opens) (hU : genericPoint X ∈ U) :
    Function.Bijective (α.app (op U)) := by
  have hgerm (a : A) : S.germ U (genericPoint X) hU (α.app (op U) a) =
      (TopCat.Presheaf.stalkFunctor AddCommGrpCat (genericPoint X)).map α
        (TopCat.Presheaf.germ (C := AddCommGrpCat.{u}) ((Functor.const (Opens X)ᵒᵖ).obj A) ⊤
          (genericPoint X) trivial a) :=
    (TopCat.Presheaf.stalkFunctor_map_germ_apply U (genericPoint X) hU α a).symm.trans
      (congrArg _ (TopCat.Presheaf.germ_res_apply ((Functor.const (Opens X)ᵒᵖ).obj A)
        (homOfLE le_top : U ⟶ ⊤) (genericPoint X) hU a))
  refine ⟨fun a b hab => ?_, fun s => ?_⟩
  · exact eq_of_germ_top_const_eq X A
      ((hα (genericPoint X)).1 (((hgerm a).symm.trans (congrArg _ hab)).trans (hgerm b)))
  · obtain ⟨z, hz⟩ := (hα (genericPoint X)).2 (S.germ U (genericPoint X) hU s)
    obtain ⟨a, rfl⟩ := exists_germ_top_const X A z
    exact ⟨a, germ_genericPoint_injective X hS α hα U hU ((hgerm a).trans hz)⟩

private abbrev genericStalkSheafifyAb :
    (genericStalkTensorPresheaf X F).presheaf ⟶
      (constantGenericStalkModuleSheaf X F).val.presheaf :=
  (PresheafOfModules.toPresheaf (constFFRingSheaf X).obj).map (genericStalkSheafifyUnit X F)

private lemma genericStalkSheafifyAb_isIso_stalk (x : X) :
    IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
      (genericStalkSheafifyAb X F)) := by
  dsimp [genericStalkSheafifyAb, genericStalkSheafifyUnit]
  exact TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x AddCommGrpCat.{u}
    (genericStalkTensorPresheaf X F).presheaf

private abbrev genericStalkTmulOneAb :
    (Functor.const (Opens X)ᵒᵖ).obj
        (AddCommGrpCat.of (F.presheaf.stalk (genericPoint X))) ⟶
      (genericStalkTensorPresheaf X F).presheaf where
  app V := AddCommGrpCat.ofHom
    ((ConcreteCategory.hom ((genericStalkTmulOne X F).app V)).toAddMonoidHom)
  naturality := by
    intro V W i
    ext m
    dsimp
    exact PresheafOfModules.naturality_apply (genericStalkTmulOne X F) i m

private lemma tensorOne_bijective {R A M : Type u} [CommRing R] [CommRing A]
    [Algebra R A] [AddCommGroup M] [Module R M]
    (h : Function.Bijective (algebraMap R A)) :
    Function.Bijective (fun m : M => (1 : A) ⊗ₜ[R] m) := by
  let e : R ≃ₐ[R] A := AlgEquiv.ofBijective (Algebra.ofId R A) h
  let q := (TensorProduct.lid R M).symm.trans
    (TensorProduct.congr e.toLinearEquiv (LinearEquiv.refl R M))
  convert q.bijective using 1
  ext m
  simp [q]

private lemma genericStalkTmulOneAb_app_bijective (V : X.Opens)
    (hV : genericPoint X ∈ V) :
    Function.Bijective ((genericStalkTmulOneAb X F).app (op V)) := by
  let : Module X.functionField (F.presheaf.stalk (genericPoint X)) :=
    PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
      (R := X.presheaf) F.val (genericPoint X)
  let : Algebra X.functionField ((constFFSheaf X).obj.obj (op V)) :=
    ((constFFUnit X).app (op V)).hom.toAlgebra
  have h : Function.Bijective (fun m : F.presheaf.stalk (genericPoint X) =>
      (1 : (constFFSheaf X).obj.obj (op V)) ⊗ₜ[X.functionField] m) :=
    tensorOne_bijective (constFFUnit_app_bijective X V hV)
  have key : ∀ m : (genericStalkPresheaf X F).obj (op V),
      (genericStalkTmulOneAb X F).app (op V) m =
        (1 : (constFFSheaf X).obj.obj (op V)) ⊗ₜ[X.functionField] m := fun m =>
    DCAG.PresheafOfModules.ChangeOfRings.changeOfRingsAdjunction_unit_app_apply (constFFUnit X)
      (genericStalkPresheaf X F) (op V) m
  exact ⟨fun a b hab => h.1 ((key a).symm.trans (hab.trans (key b))),
    fun z => by obtain ⟨w, hw⟩ := h.2 z; exact ⟨w, (key w).trans hw⟩⟩

private abbrev genericStalkConstantSectionNat :
    (Functor.const (Opens X)ᵒᵖ).obj
        (AddCommGrpCat.of (F.presheaf.stalk (genericPoint X))) ⟶
      (constantGenericStalkModuleSheaf X F).val.presheaf :=
  genericStalkTmulOneAb X F ≫ genericStalkSheafifyAb X F

private lemma genericStalkConstantSectionNat_app (U : X.Opens)
    (m : (genericStalkPresheaf X F).obj (op U)) :
    (genericStalkConstantSectionNat X F).app (op U) m =
      constantGenericStalkModuleSection X F U m :=
  (cgsSection_eq X F U m).symm

/-- On an integral scheme, the constant-section map of the constant generic-stalk module sheaf
is bijective over every open set containing the generic point. -/
theorem constantGenericStalkModuleSection_bijective (U : X.Opens)
    (hU : genericPoint X ∈ U) :
    Function.Bijective (constantGenericStalkModuleSection X F U) := by
  have hstalk (x : X) : Function.Bijective
      ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
        (genericStalkConstantSectionNat X F)) := by
    have := genericStalkSheafifyAb_isIso_stalk X F x
    have h1 : Function.Bijective
        ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
          (genericStalkTmulOneAb X F)) :=
      stalkFunctor_map_bijective_of_generic X _
        (fun V hV => genericStalkTmulOneAb_app_bijective X F V hV) x
    have h2 : Function.Bijective
        ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
          (genericStalkSheafifyAb X F)) :=
      ConcreteCategory.bijective_of_isIso _
    rw [Functor.map_comp]
    exact h2.comp h1
  have hbij := bijective_app_of_isIso_stalkFunctor X
    (AddCommGrpCat.of (F.presheaf.stalk (genericPoint X)))
    (constantGenericStalkModuleSheaf X F).val.presheaf
    (constantGenericStalkModuleSheaf X F).isSheaf
    (genericStalkConstantSectionNat X F) hstalk U hU
  refine ⟨fun a b hab => hbij.1 ((genericStalkConstantSectionNat_app X F U a).trans
    (hab.trans (genericStalkConstantSectionNat_app X F U b).symm)), fun z => ?_⟩
  obtain ⟨w, hw⟩ := hbij.2 z
  exact ⟨w, (genericStalkConstantSectionNat_app X F U w).symm.trans hw⟩

/-- The restriction maps of the constant generic-stalk module sheaf between open sets
containing the generic point are injective. -/
theorem constantGenericStalkModuleSheaf_restriction_injective {U V : X.Opens} (i : V ⟶ U)
    (hV : genericPoint X ∈ V) :
    Function.Injective ((constantGenericStalkModuleSheaf X F).val.map i.op) := by
  intro a b hab
  obtain ⟨a, rfl⟩ := (constantGenericStalkModuleSection_bijective X F U (i.le hV)).2 a
  obtain ⟨b, rfl⟩ := (constantGenericStalkModuleSection_bijective X F U (i.le hV)).2 b
  rw [← constantGenericStalkModuleSection_naturality,
    ← constantGenericStalkModuleSection_naturality] at hab
  exact congrArg _ ((constantGenericStalkModuleSection_bijective X F V hV).1 hab)

/-! ### Restriction maps of the sheaf of meromorphic sections -/

private lemma finite_irreducibleComponents_of_isIntegral :
    ∀ U : X.Opens, IsCompact (U : Set X) → (irreducibleComponents U).Finite := by
  intro U _
  by_cases h : Nonempty U
  · let := h
    simpa only [irreducibleComponents_eq_singleton] using
      Set.finite_singleton (Set.univ : Set U)
  · have : IsEmpty U := not_nonempty_iff.mp h
    have : Finite (Set U) := Finite.of_subsingleton
    exact Set.toFinite _

private lemma genericPointStalkModuleOf_restriction_isIso (η : genericPoints X)
    {U V : X.Opens} (i : V ⟶ U) (hV : genericPoint X ∈ V) :
    IsIso ((genericPointStalkModuleOf X F η).presheaf.map i.op) := by
  have hη : η.1 = genericPoint X := by
    simpa only [genericPoints_eq_singleton, Set.mem_singleton_iff] using η.2
  change IsIso (((Scheme.Modules.pushforward (X.fromSpecStalk η.1)).obj
    ((Scheme.Modules.pullback (X.fromSpecStalk η.1)).obj F)).presheaf.map i.op)
  rw [hη]
  set f := X.fromSpecStalk (genericPoint X) with hf
  have hpre (W : X.Opens) (hW : genericPoint X ∈ W) : (Opens.map f.base).obj W = ⊤ := by
    apply top_unique
    intro z _
    change f.base z ∈ W
    have : Subsingleton (Spec (X.presheaf.stalk (genericPoint X))) := by
      change Subsingleton (PrimeSpectrum X.functionField)
      infer_instance
    have hz : z = IsLocalRing.closedPoint (X.presheaf.stalk (genericPoint X)) :=
      Subsingleton.elim _ _
    rw [hz, hf, X.fromSpecStalk_closedPoint]
    exact hW
  have he : (Opens.map f.base).obj V = (Opens.map f.base).obj U :=
    (hpre V hV).trans (hpre U (i.le hV)).symm
  have : IsIso ((Opens.map f.base).map i) := by
    have hid : (Opens.map f.base).map i = eqToHom he := Subsingleton.elim _ _
    rw [hid]
    infer_instance
  change IsIso (((Scheme.Modules.pullback f).obj F).presheaf.map
    ((Opens.map f.base).map i).op)
  infer_instance

private lemma meromorphicSections_restriction_isIso [F.IsQuasicoherent]
    {U V : X.Opens} (i : V ⟶ U) (hV : genericPoint X ∈ V) :
    IsIso ((meromorphicSections X F).presheaf.map i.op) := by
  classical
  let η : genericPoints X := ⟨genericPoint X, by simp [genericPoints_eq_singleton]⟩
  let : Unique (genericPoints X) :=
    { default := η
      uniq := fun x => Subtype.ext (by
        simpa only [genericPoints_eq_singleton, Set.mem_singleton_iff] using x.2) }
  let e := (nonempty_meromorphicSections_iso_product_genericPointStalks_of_isReduced X
      (finite_irreducibleComponents_of_isIntegral X) F).some ≪≫
    productUniqueIso (fun η : genericPoints X => genericPointStalkModuleOf X F η)
  let a : (meromorphicSections X F).presheaf ≅ (genericPointStalkModuleOf X F η).presheaf :=
    (Scheme.Modules.toPresheaf X).mapIso e
  have := genericPointStalkModuleOf_restriction_isIso X F η i hV
  have hh := a.hom.naturality i.op
  have hmap : IsIso (a.hom.app (op U) ≫
    (genericPointStalkModuleOf X F η).presheaf.map i.op) := inferInstance
  rw [← hh] at hmap
  exact IsIso.of_isIso_comp_right _ (a.hom.app (op V))

/-! ### Germs at the generic point -/

private lemma germ_bijective_of_restrictions {Y : TopCat.{u}}
    (P : TopCat.Presheaf AddCommGrpCat.{u} Y) (y : Y)
    (hres : ∀ {U V : Opens Y} (i : V ⟶ U), y ∈ V → Function.Bijective (P.map i.op))
    (U : Opens Y) (hU : y ∈ U) : Function.Bijective (P.germ U y hU) := by
  constructor
  · intro a b hab
    obtain ⟨W, hW, i₁, i₂, he⟩ := P.germ_eq y hU hU a b hab
    have hi : i₁ = i₂ := Subsingleton.elim _ _
    subst hi
    exact (hres i₁ hW).1 he
  · intro m
    obtain ⟨V, hV, n, rfl⟩ := P.exists_germ_eq m
    have hW : y ∈ U ⊓ V := ⟨hU, hV⟩
    let i : U ⊓ V ⟶ U := homOfLE inf_le_left
    let j : U ⊓ V ⟶ V := homOfLE inf_le_right
    obtain ⟨a, ha⟩ := (hres i hW).2 (P.map j.op n)
    refine ⟨a, (P.germ_res_apply i y hW a).symm.trans ?_⟩
    rw [ha]
    exact P.germ_res_apply j y hW n

private lemma meromorphicSections_germ_bijective [F.IsQuasicoherent] (U : X.Opens)
    (hU : genericPoint X ∈ U) :
    Function.Bijective
      ((meromorphicSections X F).presheaf.germ U (genericPoint X) hU) :=
  germ_bijective_of_restrictions _ _
    (fun i hi => by
      have := meromorphicSections_restriction_isIso X F i hi
      exact ConcreteCategory.bijective_of_isIso _) U hU

variable (adj : DCAG.Sheaves.ChangeOfRings.changeOfRings (Opens.grothendieckTopology X)
      (toTotalQuotientSheaf X.sheaf) ⊣
    SheafOfModules.restrictScalars
      ((sheafCompose (Opens.grothendieckTopology X)
        (forget₂ CommRingCat RingCat.{u})).map (toTotalQuotientSheaf X.sheaf)))

/-- The germ map at the generic point of the sheaf of meromorphic sections, as an additive
equivalence. -/
private noncomputable def meromorphicGermEquiv [F.IsQuasicoherent] (U : X.Opens)
    (hU : genericPoint X ∈ U) :
    (meromorphicSections X F).presheaf.obj (op U) ≃+
      (meromorphicSections X F).presheaf.stalk (genericPoint X) :=
  AddEquiv.ofBijective
    ((meromorphicSections X F).presheaf.germ U (genericPoint X) hU).hom
    (meromorphicSections_germ_bijective X F U hU)

/-- The inverse of the germ map at the generic point: an element of the generic stalk of `F`
determines a meromorphic section over any open set containing the generic point. -/
private def genericLift [F.IsQuasicoherent] (U : X.Opens)
    (hU : genericPoint X ∈ U) :
    F.presheaf.stalk (genericPoint X) →+
      (meromorphicSectionSheaf X.sheaf F).val.obj (op U) :=
  (meromorphicGermEquiv X F U hU).symm.toAddMonoidHom.comp
      ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} (genericPoint X)).map
        ((Scheme.Modules.toPresheaf X).map (adj.unit.app F))).hom

private lemma genericLift_germ [F.IsQuasicoherent] (U : X.Opens)
    (hU : genericPoint X ∈ U) (m : F.val.obj (op U)) :
    genericLift X F adj U hU (F.presheaf.germ U (genericPoint X) hU m) =
      (adj.unit.app F).val.app (op U) m := by
  have hg := TopCat.Presheaf.stalkFunctor_map_germ_apply U (genericPoint X) hU
    ((Scheme.Modules.toPresheaf X).map (adj.unit.app F)) m
  change (meromorphicGermEquiv X F U hU).symm
    (((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} (genericPoint X)).map
      ((Scheme.Modules.toPresheaf X).map (adj.unit.app F)))
        (F.presheaf.germ U (genericPoint X) hU m)) = _
  exact (congrArg _ hg).trans ((meromorphicGermEquiv X F U hU).symm_apply_apply _)

private lemma genericLift_naturality [F.IsQuasicoherent] {U V : X.Opens} (i : V ⟶ U)
    (hU : genericPoint X ∈ U) (hV : genericPoint X ∈ V)
    (m : F.presheaf.stalk (genericPoint X)) :
    (meromorphicSectionSheaf X.sheaf F).val.map i.op (genericLift X F adj U hU m) =
      genericLift X F adj V hV m := by
  apply (meromorphicSections_germ_bijective X F V hV).1
  have h1 : (meromorphicSections X F).presheaf.germ V (genericPoint X) hV
        ((meromorphicSections X F).presheaf.map i.op (genericLift X F adj U hU m)) =
      (meromorphicSections X F).presheaf.germ U (genericPoint X) hU
        (genericLift X F adj U hU m) :=
    TopCat.Presheaf.germ_res_apply _ i (genericPoint X) hV _
  refine h1.trans ?_
  exact ((meromorphicGermEquiv X F U hU).apply_symm_apply _).trans
    ((meromorphicGermEquiv X F V hV).apply_symm_apply _).symm

/-- A sheaf of modules on `X` has only one section over an open set missing the generic point. -/
private lemma eq_of_genericPoint_notMem {R : TopCat.Sheaf RingCat.{u} X}
    (N : SheafOfModules.{u} R) {U : (Opens X)ᵒᵖ} (h : genericPoint X ∉ U.unop)
    (a b : N.val.obj U) : a = b := by
  have : U = op ⊥ := by
    rw [← Opposite.op_unop U, Opens.eq_bot_of_genericPoint_notMem h]
  subst this
  exact @Subsingleton.elim _ (SheafOfModules.subsingleton_obj_bot R N) a b

private abbrev constRestricted :=
  (SheafOfModules.restrictScalars
    ((sheafCompose (Opens.grothendieckTopology X)
      (forget₂ CommRingCat RingCat.{u})).map
        (totalQuotientSheafIsoConstant X).val.hom)).obj (constantGenericStalkModuleSheaf X F)

/-- The constant sheaf on the generic stalk as a sheaf of `𝒪_X`-modules. -/
private abbrev constUnderlying : X.Modules :=
  (SheafOfModules.restrictScalars
    ((sheafCompose (Opens.grothendieckTopology X)
      (forget₂ CommRingCat RingCat.{u})).map (toTotalQuotientSheaf X.sheaf))).obj
    (constRestricted X F)

/-- A section of `F` is sent to the constant section of its germ at the generic point, and to `0`
over an open set missing the generic point. -/
private def germConstantSection (U : (Opens X)ᵒᵖ) :
    F.val.obj U →+ (constUnderlying X F).val.obj U := by
  classical
  exact if h : genericPoint X ∈ U.unop then
    (AddMonoidHom.mk' (constantGenericStalkModuleSection X F U.unop)
      (constantGenericStalkModuleSection_add X F U.unop)).comp
        (F.presheaf.germ U.unop (genericPoint X) h).hom
  else 0

private lemma germConstantSection_apply (U : (Opens X)ᵒᵖ) (h : genericPoint X ∈ U.unop)
    (m : F.val.obj U) :
    germConstantSection X F U m =
      constantGenericStalkModuleSection X F U.unop
        (F.presheaf.germ U.unop (genericPoint X) h m) := by
  classical
  exact DFunLike.congr_fun (dite_eq_left h) m

private lemma germConstantSection_smul (U : (Opens X)ᵒᵖ) (r : X.ringCatSheaf.obj.obj U)
    (m : F.val.obj U) :
    germConstantSection X F U (r • m) = r • germConstantSection X F U m := by
  by_cases h : genericPoint X ∈ U.unop
  · have hprop : ((sheafCompose (Opens.grothendieckTopology X)
            (forget₂ CommRingCat RingCat.{u})).map
          (totalQuotientSheafIsoConstant X).val.hom).hom.app (op U.unop)
          (((sheafCompose (Opens.grothendieckTopology X)
            (forget₂ CommRingCat RingCat.{u})).map
              (toTotalQuotientSheaf X.sheaf)).hom.app (op U.unop) r) =
        (constFFRingUnit X).app (op U.unop) (X.presheaf.germ U.unop (genericPoint X) h r) :=
      (totalQuotientSheafIsoConstant X).property U.unop r h
    rw [germConstantSection_apply X F U h, germConstantSection_apply X F U h]
    refine (congrArg (constantGenericStalkModuleSection X F U.unop)
      (PresheafOfModules.germ_smul F.val (genericPoint X) U.unop h r m)).trans
        ((constantSection_smul X F U.unop _ _).trans ?_)
    exact (congrArg (fun s : (constFFRingSheaf X).obj.obj (op U.unop) =>
      s • constantGenericStalkModuleSection X F U.unop
        (F.presheaf.germ U.unop (genericPoint X) h m)) hprop).symm
  · exact eq_of_genericPoint_notMem X _ h _ _

private lemma germConstantSection_naturality {U V : (Opens X)ᵒᵖ} (i : U ⟶ V) (m : F.val.obj U) :
    germConstantSection X F V (F.val.map i m) =
      (constUnderlying X F).val.map i (germConstantSection X F U m) := by
  by_cases hV : genericPoint X ∈ V.unop
  · have hU : genericPoint X ∈ U.unop := i.unop.le hV
    exact (germConstantSection_apply X F V hV _).trans
      ((congrArg (constantGenericStalkModuleSection X F V.unop)
        (TopCat.Presheaf.germ_res_apply F.presheaf i.unop (genericPoint X) hV m)).trans
          ((constantGenericStalkModuleSection_naturality X F i.unop _).trans
            (congrArg _ (germConstantSection_apply X F U hU m).symm)))
  · exact eq_of_genericPoint_notMem X _ hV _ _

/-- The `𝒪_X`-linear map from `F` to the constant sheaf on its generic stalk. -/
private def toConstantGenericStalk : F ⟶ constUnderlying X F :=
  ⟨{ app := fun U => ModuleCat.ofHom (X := F.val.obj U) (Y := (constUnderlying X F).val.obj U)
      { germConstantSection X F U with map_smul' := germConstantSection_smul X F U }
     naturality := fun i => by
      ext m
      exact germConstantSection_naturality X F i m }⟩

/-- The comparison morphism from the sheaf of meromorphic sections to the constant sheaf on
the generic stalk, obtained from `toConstantGenericStalk` by the adjunction. -/
private noncomputable def meromorphicSectionHomConstant :
    meromorphicSectionSheaf X.sheaf F ⟶ constRestricted X F :=
  (adj.homEquiv F (constRestricted X F)).symm (toConstantGenericStalk X F)

private lemma toConstantGenericStalk_app (U : X.Opens) (h : genericPoint X ∈ U)
    (m : F.val.obj (op U)) :
    (toConstantGenericStalk X F).val.app (op U) m =
      constantGenericStalkModuleSection X F U
        (F.presheaf.germ U (genericPoint X) h m) :=
  germConstantSection_apply X F (op U) h m

private lemma meromorphicSectionHomConstant_unit (U : X.Opens) (m : F.val.obj (op U))
    (h : genericPoint X ∈ U) :
    (meromorphicSectionHomConstant X F adj).val.app (op U)
        ((adj.unit.app F).val.app (op U) m) =
      constantGenericStalkModuleSection X F U
        (F.presheaf.germ U (genericPoint X) h m) := by
  have he := (Adjunction.homEquiv_apply adj F (constRestricted X F)
      (meromorphicSectionHomConstant X F adj)).symm.trans
    ((adj.homEquiv F (constRestricted X F)).apply_symm_apply (toConstantGenericStalk X F))
  have he' := congrArg (fun k => k.val.app (op U) m) he
  exact he'.trans (toConstantGenericStalk_app X F U h m)

/-! ### The inverse of the comparison -/

private noncomputable def constantSectionAddEquiv (U : X.Opens)
    (hU : genericPoint X ∈ U) :
    F.presheaf.stalk (genericPoint X) ≃+
      (constantGenericStalkModuleSheaf X F).val.obj (op U) :=
  AddEquiv.ofBijective
    (AddMonoidHom.mk' (constantGenericStalkModuleSection X F U)
      (constantGenericStalkModuleSection_add X F U))
    (constantGenericStalkModuleSection_bijective X F U hU)

private noncomputable def inverseConstantApp [F.IsQuasicoherent] (U : (Opens X)ᵒᵖ) :
    (constantGenericStalkModuleSheaf X F).val.presheaf.obj U ⟶
      (meromorphicSectionSheaf X.sheaf F).val.presheaf.obj U := by
  classical
  exact if hU : genericPoint X ∈ U.unop then
    AddCommGrpCat.ofHom ((genericLift X F adj U.unop hU).comp
      (constantSectionAddEquiv X F U.unop hU).symm.toAddMonoidHom)
  else 0

private lemma inverseConstantApp_eq_of_mem [F.IsQuasicoherent] (U : (Opens X)ᵒᵖ)
    (hU : genericPoint X ∈ U.unop) :
    inverseConstantApp X F adj U = AddCommGrpCat.ofHom
      ((genericLift X F adj U.unop hU).comp
        (constantSectionAddEquiv X F U.unop hU).symm.toAddMonoidHom) := by
  classical
  change (if hx : genericPoint X ∈ U.unop then
      AddCommGrpCat.ofHom ((genericLift X F adj U.unop hx).comp
        (constantSectionAddEquiv X F U.unop hx).symm.toAddMonoidHom) else 0) = _
  exact dite_eq_left hU

private lemma inverseConstantApp_section [F.IsQuasicoherent] (U : (Opens X)ᵒᵖ)
    (hU : genericPoint X ∈ U.unop) (s : F.presheaf.stalk (genericPoint X)) :
    inverseConstantApp X F adj U
        (constantGenericStalkModuleSection X F U.unop s) =
      genericLift X F adj U.unop hU s := by
  rw [inverseConstantApp_eq_of_mem X F adj U hU]
  change (genericLift X F adj U.unop hU)
    ((constantSectionAddEquiv X F U.unop hU).symm
      (constantGenericStalkModuleSection X F U.unop s)) = _
  rw [show constantGenericStalkModuleSection X F U.unop s =
    constantSectionAddEquiv X F U.unop hU s from rfl, AddEquiv.symm_apply_apply]

private lemma inverseConstantApp_unit [F.IsQuasicoherent] (U : (Opens X)ᵒᵖ)
    (hU : genericPoint X ∈ U.unop) (m : F.val.obj U) :
    inverseConstantApp X F adj U
        ((toConstantGenericStalk X F).val.app U m) =
      (adj.unit.app F).val.app U m := by
  rw [toConstantGenericStalk_app X F U.unop hU m,
    inverseConstantApp_section X F adj U hU, genericLift_germ]

/-! ### Local descriptions -/

private lemma meromorphicFunction_locally_fromStructure (U : X.Opens)
    (hU : genericPoint X ∈ U)
    (r : (totalQuotientSheaf X.sheaf).obj.obj (op U)) :
    ∃ (V : X.Opens) (_hV : genericPoint X ∈ V) (i : V ⟶ U) (a : Γ(X, V)),
      (totalQuotientSheaf X.sheaf).obj.map i.op r =
        (toTotalQuotientSheaf X.sheaf).hom.app (op V) a := by
  classical
  obtain ⟨t, ht⟩ := (constFFUnit_app_bijective X U hU).2
    ((totalQuotientSheafIsoConstant X).val.hom.hom.app (op U) r)
  obtain ⟨V, hV, a, ha⟩ := X.presheaf.exists_germ_eq t
  have hW : genericPoint X ∈ U ⊓ V := ⟨hU, hV⟩
  refine ⟨U ⊓ V, hW, homOfLE inf_le_left, X.presheaf.map (homOfLE inf_le_right).op a, ?_⟩
  have : IsIso ((totalQuotientSheafIsoConstant X).val.hom.hom.app (op (U ⊓ V))) :=
    (((sheafToPresheaf (Opens.grothendieckTopology X) CommRingCat).mapIso
      (totalQuotientSheafIsoConstant X).val).app (op (U ⊓ V))).isIso_hom
  apply (ConcreteCategory.bijective_of_isIso
    ((totalQuotientSheafIsoConstant X).val.hom.hom.app (op (U ⊓ V)))).1
  let i : U ⊓ V ⟶ U := homOfLE inf_le_left
  have hnat := CategoryTheory.congr_fun
    ((totalQuotientSheafIsoConstant X).val.hom.hom.naturality i.op) r
  have hunit := CategoryTheory.congr_fun ((constFFUnit X).naturality i.op) t
  have hgerm := (TopCat.Presheaf.germ_res_apply X.presheaf
    (homOfLE (inf_le_right : U ⊓ V ≤ V)) (genericPoint X) hW a).trans ha
  exact hnat.trans ((congrArg (fun z => (constFFSheaf X).obj.map i.op z) ht.symm).trans
    (hunit.symm.trans ((congrArg (fun z => (constFFUnit X).app (op (U ⊓ V)) z) hgerm.symm).trans
      ((totalQuotientSheafIsoConstant X).property (U ⊓ V) _ hW).symm)))

private lemma constantModule_locally_fromModule (U : X.Opens)
    (hU : genericPoint X ∈ U)
    (n : (constantGenericStalkModuleSheaf X F).val.obj (op U)) :
    ∃ (V : X.Opens) (_hV : genericPoint X ∈ V) (i : V ⟶ U) (m : F.val.obj (op V)),
      (constantGenericStalkModuleSheaf X F).val.map i.op n =
        (toConstantGenericStalk X F).val.app (op V) m := by
  classical
  obtain ⟨t, rfl⟩ := (constantGenericStalkModuleSection_bijective X F U hU).2 n
  obtain ⟨V, hV, m, hm⟩ := F.presheaf.exists_germ_eq t
  have hW : genericPoint X ∈ U ⊓ V := ⟨hU, hV⟩
  refine ⟨U ⊓ V, hW, homOfLE inf_le_left,
    F.val.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op m, ?_⟩
  refine (constantGenericStalkModuleSection_naturality X F
    (homOfLE (inf_le_left : U ⊓ V ≤ U)) t).symm.trans ?_
  refine Eq.trans ?_ (toConstantGenericStalk_app X F (U ⊓ V) hW _).symm
  refine congrArg _ ?_
  have hres : F.presheaf.germ (U ⊓ V) (genericPoint X) hW
      (F.val.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op m) =
      F.presheaf.germ V (genericPoint X) hV m :=
    TopCat.Presheaf.germ_res_apply F.presheaf
      (homOfLE (inf_le_right : U ⊓ V ≤ V)) (genericPoint X) hW m
  exact (hres.trans hm).symm

private noncomputable def inverseConstantPresheaf [F.IsQuasicoherent] :
    (constRestricted X F).val.presheaf ⟶
      (meromorphicSectionSheaf X.sheaf F).val.presheaf where
  app U := inverseConstantApp X F adj U
  naturality := by
    intro U V i
    ext n
    by_cases hV : genericPoint X ∈ V.unop
    · have hU : genericPoint X ∈ U.unop := i.unop.le hV
      obtain ⟨s, hs⟩ := (constantGenericStalkModuleSection_bijective X F U.unop hU).2 n
      have hres : (constRestricted X F).val.presheaf.map i n =
          constantGenericStalkModuleSection X F V.unop s := by
        refine Eq.trans ?_
          (constantGenericStalkModuleSection_naturality X F i.unop s).symm
        exact congrArg _ hs.symm
      change inverseConstantApp X F adj V ((constRestricted X F).val.presheaf.map i n) =
        (meromorphicSectionSheaf X.sheaf F).val.presheaf.map i
          (inverseConstantApp X F adj U n)
      rw [hres, inverseConstantApp_section X F adj V hV, ← hs,
        inverseConstantApp_section X F adj U hU]
      exact (genericLift_naturality X F adj i.unop hU hV s).symm
    · exact eq_of_genericPoint_notMem X _ hV _ _

private abbrev ringTQ := DCAG.Sheaves.Differentials.ringSheaf (C := Opens X)
  (J := Opens.grothendieckTopology X) (totalQuotientSheaf X.sheaf)

private abbrev ringToTQ : X.ringCatSheaf ⟶ ringTQ X :=
  (sheafCompose (Opens.grothendieckTopology X)
    (forget₂ CommRingCat RingCat.{u})).map (toTotalQuotientSheaf X.sheaf)

/-- On an open set containing the generic point, the inverse presheaf map carries the
image of the extension-of-scalars unit semilinearly. -/
private lemma inverseConstantApp_smul_unit [F.IsQuasicoherent] (W : X.Opens)
    (hW : genericPoint X ∈ W) (a : X.ringCatSheaf.obj.obj (op W))
    (m : F.val.obj (op W)) :
    (inverseConstantPresheaf X F adj).app (op W)
        (a • (toConstantGenericStalk X F).val.app (op W) m) =
      ((ringToTQ X).hom.app (op W) a) •
        (inverseConstantPresheaf X F adj).app (op W)
          ((toConstantGenericStalk X F).val.app (op W) m) := by
  have hγ := map_smul (ConcreteCategory.hom
    ((toConstantGenericStalk X F).val.app (op W))) a m
  have hunit := map_smul (ConcreteCategory.hom ((adj.unit.app F).val.app (op W))) a m
  refine (congrArg (fun z => (inverseConstantPresheaf X F adj).app (op W) z) hγ.symm).trans ?_
  refine (inverseConstantApp_unit X F adj (op W) hW (a • m)).trans ?_
  refine hunit.trans ?_
  exact congrArg (fun z => ((ringToTQ X).hom.app (op W) a) • z)
    (inverseConstantApp_unit X F adj (op W) hW m).symm

private lemma inverseConstantApp_smul_aux [F.IsQuasicoherent] (W : X.Opens)
    (hW : genericPoint X ∈ W)
    (rho : (ringTQ X).obj.obj (op W)) (a : X.ringCatSheaf.obj.obj (op W))
    (hrho : rho = (ringToTQ X).hom.app (op W) a)
    (t : (constRestricted X F).val.obj (op W)) (m : F.val.obj (op W))
    (ht : t = (toConstantGenericStalk X F).val.app (op W) m) :
    (inverseConstantPresheaf X F adj).app (op W) (rho • t) =
      rho • (inverseConstantPresheaf X F adj).app (op W) t := by
  subst hrho
  subst ht
  exact inverseConstantApp_smul_unit X F adj W hW a m

/-- Around the generic point, a meromorphic function comes from the structure sheaf and a section of
the constant sheaf from `F`, on a common open set. -/
private lemma exists_map_eq_and_map_eq (U : X.Opens) (hU : genericPoint X ∈ U)
    (r : (ringTQ X).obj.obj (op U)) (n : (constRestricted X F).val.obj (op U)) :
    ∃ (W : X.Opens) (_ : genericPoint X ∈ W) (k : W ⟶ U) (a : X.ringCatSheaf.obj.obj (op W))
      (m : F.val.obj (op W)),
      (ringTQ X).obj.map k.op r = (ringToTQ X).hom.app (op W) a ∧
        (constRestricted X F).val.map k.op n = (toConstantGenericStalk X F).val.app (op W) m := by
  obtain ⟨V, hV, i, a, ha⟩ := meromorphicFunction_locally_fromStructure X U hU r
  obtain ⟨W, hW, j, m, hm⟩ := constantModule_locally_fromModule X F V hV
    ((constRestricted X F).val.map i.op n)
  refine ⟨W, hW, j ≫ i, X.ringCatSheaf.obj.map j.op a, m, ?_, ?_⟩
  · exact (CategoryTheory.congr_fun ((ringTQ X).obj.map_comp i.op j.op) r).trans
      ((congrArg (fun z => (ringTQ X).obj.map j.op z) ha).trans
        (CategoryTheory.congr_fun ((ringToTQ X).hom.naturality j.op) a).symm)
  · exact (CategoryTheory.congr_fun
      ((constRestricted X F).val.presheaf.map_comp i.op j.op) n).trans hm

private lemma inverseConstantApp_smul [F.IsQuasicoherent] (U : (Opens X)ᵒᵖ)
    (r : (ringTQ X).obj.obj U) (n : (constRestricted X F).val.obj U) :
    (inverseConstantPresheaf X F adj).app U (r • n) =
      r • (inverseConstantPresheaf X F adj).app U n := by
  by_cases hU : genericPoint X ∈ U.unop
  · obtain ⟨W, hW, k, a, m, hr, hn⟩ := exists_map_eq_and_map_eq X F U.unop hU r n
    have _ := meromorphicSections_restriction_isIso X F k hW
    refine (ConcreteCategory.bijective_of_isIso
      ((meromorphicSections X F).presheaf.map k.op)).1 ?_
    have hb (s : (constRestricted X F).val.obj U) :
        (meromorphicSectionSheaf X.sheaf F).val.map k.op
            ((inverseConstantPresheaf X F adj).app U s) =
          (inverseConstantPresheaf X F adj).app (op W)
            ((constRestricted X F).val.map k.op s) :=
      (CategoryTheory.congr_fun ((inverseConstantPresheaf X F adj).naturality k.op) s).symm
    refine ((hb (r • n)).trans (congrArg (fun z => (inverseConstantPresheaf X F adj).app (op W) z)
      (PresheafOfModules.map_smul (constRestricted X F).val k.op r n))).trans ?_
    refine (inverseConstantApp_smul_aux X F adj W hW _ a hr _ m hn).trans ?_
    exact (congrArg (fun z => (ringTQ X).obj.map k.op r • z) (hb n).symm).trans
      (PresheafOfModules.map_smul (meromorphicSectionSheaf X.sheaf F).val k.op r _).symm
  · exact eq_of_genericPoint_notMem X _ hU _ _

private noncomputable def inverseConstant [F.IsQuasicoherent] :
    constRestricted X F ⟶ meromorphicSectionSheaf X.sheaf F :=
  ⟨PresheafOfModules.homMk (inverseConstantPresheaf X F adj)
    (inverseConstantApp_smul X F adj)⟩

private lemma meromorphicSectionHomConstant_comp_inverse [F.IsQuasicoherent] :
    meromorphicSectionHomConstant X F adj ≫ inverseConstant X F adj = 𝟙 _ := by
  classical
  refine (adj.homEquiv F (meromorphicSectionSheaf X.sheaf F)).injective ?_
  refine (Adjunction.homEquiv_apply adj F _ _).trans
    (Eq.trans ?_ (Adjunction.homEquiv_apply adj F _ _).symm)
  ext U m
  by_cases hU : genericPoint X ∈ U.unop
  · exact ((congrArg (fun z => (inverseConstantPresheaf X F adj).app U z)
      (meromorphicSectionHomConstant_unit X F adj U.unop m hU)).trans
        ((inverseConstantApp_section X F adj U hU _).trans
          (genericLift_germ X F adj U.unop hU m)))
  · exact eq_of_genericPoint_notMem X _ hU _ _

private lemma inverse_comp_meromorphicSectionHomConstant [F.IsQuasicoherent] :
    inverseConstant X F adj ≫ meromorphicSectionHomConstant X F adj = 𝟙 _ := by
  classical
  ext U n
  by_cases hU : genericPoint X ∈ U.unop
  · obtain ⟨V, hV, i, m, hm⟩ := constantModule_locally_fromModule X F U.unop hU n
    refine constantGenericStalkModuleSheaf_restriction_injective X F i hV ?_
    have hfnat : (constantGenericStalkModuleSheaf X F).val.map i.op
          ((meromorphicSectionHomConstant X F adj).val.app U
            ((inverseConstantPresheaf X F adj).app U n)) =
        (meromorphicSectionHomConstant X F adj).val.app (op V)
          ((meromorphicSectionSheaf X.sheaf F).val.map i.op
            ((inverseConstantPresheaf X F adj).app U n)) :=
      (PresheafOfModules.naturality_apply
        (meromorphicSectionHomConstant X F adj).val i.op _).symm
    have hbnat : (meromorphicSectionSheaf X.sheaf F).val.map i.op
          ((inverseConstantPresheaf X F adj).app U n) =
        (inverseConstantPresheaf X F adj).app (op V)
          ((constantGenericStalkModuleSheaf X F).val.map i.op n) :=
      (CategoryTheory.congr_fun
        ((inverseConstantPresheaf X F adj).naturality i.op) n).symm
    refine hfnat.trans ?_
    refine (congrArg (fun z => (meromorphicSectionHomConstant X F adj).val.app (op V) z)
      hbnat).trans ?_
    refine (congrArg (fun z => (meromorphicSectionHomConstant X F adj).val.app (op V)
      ((inverseConstantPresheaf X F adj).app (op V) z)) hm).trans ?_
    refine (congrArg (fun z => (meromorphicSectionHomConstant X F adj).val.app (op V) z)
      (inverseConstantApp_unit X F adj (op V) hV m)).trans ?_
    refine (meromorphicSectionHomConstant_unit X F adj V m hV).trans ?_
    exact ((toConstantGenericStalk_app X F V hV m).symm).trans hm.symm
  · exact eq_of_genericPoint_notMem X _ hU _ _

/-- On an integral scheme the sheaf of meromorphic sections of a quasi-coherent module `F` is
isomorphic, over the sheaf of meromorphic functions, to the constant sheaf on the stalk of `F` at
the generic point. For every adjunction `adj` between extension and restriction of scalars, the
isomorphism may be chosen to carry the image of a section under the unit of `adj` to the constant
section of its germ at the generic point ([Stacks, Tag 01X5 (2)]). -/
@[stacks 01X5 "part (2)", ega "I 7.3.6" "integral case"]
theorem nonempty_meromorphicSectionSheafIsoConstant [F.IsQuasicoherent] :
    Nonempty { e : meromorphicSectionSheaf X.sheaf F ≅
      (SheafOfModules.restrictScalars
        ((sheafCompose (Opens.grothendieckTopology X)
          (forget₂ CommRingCat RingCat.{u})).map
            (totalQuotientSheafIsoConstant X).val.hom)).obj
        (constantGenericStalkModuleSheaf X F) //
      ∀ (U : X.Opens) (m : F.val.obj (Opposite.op U))
        (h : genericPoint X ∈ U),
        (e.hom.val.app (Opposite.op U))
          ((adj.unit.app F).val.app (Opposite.op U) m) =
          constantGenericStalkModuleSection X F U
            (F.presheaf.germ U (genericPoint X) h m) } := by
  have : IsIso (meromorphicSectionHomConstant X F adj) :=
    ⟨⟨inverseConstant X F adj, meromorphicSectionHomConstant_comp_inverse X F adj,
      inverse_comp_meromorphicSectionHomConstant X F adj⟩⟩
  exact ⟨⟨asIso (meromorphicSectionHomConstant X F adj),
    fun U m h => meromorphicSectionHomConstant_unit X F adj U m h⟩⟩

/-- An isomorphism between the sheaf of meromorphic sections of a quasi-coherent module on an
integral scheme and the constant sheaf on its generic stalk, carrying the image of a section under
the unit of `DCAG.Sheaves.RingedToposModules.extendRestrictScalarsAdjunction` to the constant
section determined by its germ at the generic point. -/
noncomputable def meromorphicSectionSheafIsoConstant [F.IsQuasicoherent] :
    { e : meromorphicSectionSheaf X.sheaf F ≅
      (SheafOfModules.restrictScalars
        ((sheafCompose (Opens.grothendieckTopology X)
          (forget₂ CommRingCat RingCat.{u})).map
            (totalQuotientSheafIsoConstant X).val.hom)).obj
        (constantGenericStalkModuleSheaf X F) //
      ∀ (U : X.Opens) (m : F.val.obj (Opposite.op U))
        (h : genericPoint X ∈ U),
        (e.hom.val.app (Opposite.op U))
          (((DCAG.Sheaves.RingedToposModules.extendRestrictScalarsAdjunction
            (Opens.grothendieckTopology X) (toTotalQuotientSheaf X.sheaf).hom
            X.ringCatSheaf.property
            (DCAG.Sheaves.Differentials.ringSheaf (totalQuotientSheaf X.sheaf)).property).unit.app
              F).val.app (Opposite.op U) m) =
          constantGenericStalkModuleSection X F U
            (F.presheaf.germ U (genericPoint X) h m) } :=
  Classical.choice (nonempty_meromorphicSectionSheafIsoConstant X F
    (DCAG.Sheaves.RingedToposModules.extendRestrictScalarsAdjunction
      (Opens.grothendieckTopology X) (toTotalQuotientSheaf X.sheaf).hom
      X.ringCatSheaf.property
      (DCAG.Sheaves.Differentials.ringSheaf (totalQuotientSheaf X.sheaf)).property))

end AlgebraicGeometry

end
