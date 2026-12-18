-- trureturing-ref: f756fd7a6fd9869b09ad875b9114a42b6a8d663d
import Target
import D5.S3.FiniteGroups.Quandles.TaTensorAssociativityRefutation
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.FinCases

open scoped Quandles

/-- The upstream result for its concrete representatives in both categories. -/
theorem ta_fixed_counterexample :
    ¬ D5.S3.FiniteGroups.Quandles.TaTensorAssociativityRefutation.claim :=
  D5.S3.FiniteGroups.Quandles.TaTensorAssociativityRefutation.result

/- The representative-independent argument below adapts the upstream finite Hom-set
proof (Apache-2.0). The upstream universal-property interface is private. -/

universe u

variable {A B C X P Q L R : Type u}
variable [Rack A] [Rack B] [Rack C] [Rack X] [Rack P] [Rack Q] [Rack L] [Rack R]

private structure TaRackBihom (A B X : Type u) [Rack A] [Rack B] [Rack X] where
  toFun : A → B → X
  map_left : ∀ a a' b, toFun (a ◃ a') b = toFun a b ◃ toFun a' b
  map_right : ∀ a b b', toFun a (b ◃ b') = toFun a b ◃ toFun a b'

private def TaRackBihom.left (f : TaRackBihom A B X) (b : B) : A →◃ X :=
  ⟨fun a => f.toFun a b, fun {a a'} => f.map_left a a' b⟩

private def TaRackBihom.right (f : TaRackBihom A B X) (a : A) : B →◃ X :=
  ⟨f.toFun a, fun {b b'} => f.map_right a b b'⟩

/-- Ta's Proposition 6.5, with the target ranging over all racks in the same universe. -/
private structure TaRackTensor (A B P : Type u) [Rack A] [Rack B] [Rack P] where
  pure : TaRackBihom A B P
  universal : ∀ (Y : Type u) [Rack Y] (f : TaRackBihom A B Y),
    ∃! g : P →◃ Y, ∀ a b, g (pure.toFun a b) = f.toFun a b

private theorem TaRackTensor.hom_ext {A B P X : Type u} [Rack A] [Rack B] [Rack P] [Rack X]
    (p : TaRackTensor A B P) {g h : P →◃ X}
    (agree : ∀ a b, g (p.pure.toFun a b) = h (p.pure.toFun a b)) : g = h := by
  let f : TaRackBihom A B X :=
    ⟨fun a b => h (p.pure.toFun a b),
      fun a a' b => by rw [p.pure.map_left, h.map_act],
      fun a b b' => by rw [p.pure.map_right, h.map_act]⟩
  obtain ⟨lift, _, unique⟩ := p.universal X f
  exact (unique g agree).trans (unique h (fun _ _ => rfl)).symm

private structure TaIsMixedHom {A B C X : Type u} [Rack A] [Rack B] [Rack C] [Rack X]
    (f : A → B → C → X) : Prop where
  map_first : ∀ a a' b c, f (a ◃ a') b c = f a b c ◃ f a' b c
  map_second : ∀ a b b' c, f a (b ◃ b') c = f a b c ◃ f a b' c
  map_third : ∀ a b c c', f a b (c ◃ c') = f a b c ◃ f a b c'

private abbrev TaMixedHom (A B C X : Type u) [Rack A] [Rack B] [Rack C] [Rack X] :=
  {f : A → B → C → X // TaIsMixedHom f}

/-- Restriction from `(A ⊗ B) ⊗ C` to its pure triples. -/
private def restrictLeft (p : TaRackTensor A B P) (l : TaRackTensor P C L)
    (g : L →◃ X) : TaMixedHom A B C X :=
  ⟨fun a b c => g (l.pure.toFun (p.pure.toFun a b) c), by
    constructor
    · intro a a' b c
      rw [p.pure.map_left, l.pure.map_left, g.map_act]
    · intro a b b' c
      rw [p.pure.map_right, l.pure.map_left, g.map_act]
    · intro a b c c'
      rw [l.pure.map_right, g.map_act]⟩

/-- Restriction from `A ⊗ (B ⊗ C)` to its pure triples. -/
private def restrictRight (q : TaRackTensor B C Q) (r : TaRackTensor A Q R)
    (g : R →◃ X) : TaMixedHom A B C X :=
  ⟨fun a b c => g (r.pure.toFun a (q.pure.toFun b c)), by
    constructor
    · intro a a' b c
      rw [r.pure.map_left, g.map_act]
    · intro a b b' c
      rw [q.pure.map_left, r.pure.map_right, g.map_act]
    · intro a b c c'
      rw [q.pure.map_right, r.pure.map_right, g.map_act]⟩

private theorem restrictLeft_injective (p : TaRackTensor A B P) (l : TaRackTensor P C L) :
    Function.Injective (restrictLeft (X := X) p l) := by
  intro g h same
  apply l.hom_ext
  intro x c
  have slices : g.comp (l.pure.left c) = h.comp (l.pure.left c) :=
    p.hom_ext fun a b => congrArg (fun f : TaMixedHom A B C X => f.val a b c) same
  exact congrArg (fun f : P →◃ X => f x) slices

private theorem restrictRight_injective (q : TaRackTensor B C Q) (r : TaRackTensor A Q R) :
    Function.Injective (restrictRight (X := X) q r) := by
  intro g h same
  apply r.hom_ext
  intro a y
  have slices : g.comp (r.pure.right a) = h.comp (r.pure.right a) :=
    q.hom_ext fun b c => congrArg (fun f : TaMixedHom A B C X => f.val a b c) same
  exact congrArg (fun f : Q →◃ X => f y) slices

/-- Currying into the pointwise rack of homomorphisms gives every left extension. -/
private theorem restrictLeft_surjective (p : TaRackTensor A B P) (l : TaRackTensor P C L)
    [Rack (C →◃ X)] (pointwise : ∀ (f g : C →◃ X) c, (f ◃ g) c = f c ◃ g c) :
    Function.Surjective (restrictLeft (X := X) p l) := by
  intro f
  let curried : TaRackBihom A B (C →◃ X) :=
    ⟨fun a b => ⟨f.val a b, fun {c c'} => f.property.map_third a b c c'⟩,
      fun a a' b => by
        apply DFunLike.ext
        intro c
        rw [pointwise]
        exact f.property.map_first a a' b c,
      fun a b b' => by
        apply DFunLike.ext
        intro c
        rw [pointwise]
        exact f.property.map_second a b b' c⟩
  obtain ⟨k, hk, _⟩ := p.universal (C →◃ X) curried
  let evaluated : TaRackBihom P C X :=
    ⟨fun x c => k x c,
      fun x x' c => by rw [k.map_act, pointwise],
      fun x c c' => (k x).map_act⟩
  obtain ⟨g, hg, _⟩ := l.universal X evaluated
  refine ⟨g, Subtype.ext (funext fun a => funext fun b => funext fun c => ?_)⟩
  exact (hg (p.pure.toFun a b) c).trans (congrArg (fun h : C →◃ X => h c) (hk a b))

private abbrev TaT := Fin 2
private abbrev TaD := Fin 3
private abbrev TaX := Fin 4

private def trivialAct (_ b : TaT) : TaT := b

/-- The reflection `b ↦ 2*a - b` modulo three. -/
private def dihedralAct (a b : TaD) : TaD := a + a - b

/-- Adjoin the element `3`, which acts trivially and is fixed by all actions. -/
private def adjoinedAct (a b : TaX) : TaX :=
  if a = 3 ∨ b = 3 then b
  else (dihedralAct (Fin.ofNat 3 a.val) (Fin.ofNat 3 b.val)).castSucc

@[instance_reducible] private def involutoryQuandle {S : Type u} (op : S → S → S)
    (distrib : ∀ a b c, op a (op b c) = op (op a b) (op a c))
    (inv : ∀ a b, op a (op a b) = b) (idem : ∀ a, op a a = a) : Quandle S where
  act := op
  self_distrib := distrib _ _ _
  invAct := op
  left_inv := inv
  right_inv := inv
  fix := idem _

private instance : Quandle TaT :=
  involutoryQuandle trivialAct (by decide) (by decide) (by decide)

private instance : Quandle TaD :=
  involutoryQuandle dihedralAct (by decide) (by decide) (by decide)

private instance : Quandle TaX :=
  involutoryQuandle adjoinedAct (by decide) (by decide) (by decide)

private abbrev PreservesAct (f : TaD → TaX) :=
  ∀ a b, f (dihedralAct a b) = adjoinedAct (f a) (f b)

private def finFunction (a b c : TaX) (i : TaD) : TaX :=
  if i = 0 then a else if i = 1 then b else c

private def PointwiseClosedAt (a : TaX) : Prop :=
  ∀ (b c : TaX) (g : TaD → TaX),
    PreservesAct (finFunction a b c) → PreservesAct g →
    PreservesAct (fun d => adjoinedAct (finFunction a b c d) (g d))

private theorem pointwise_closed_0 : PointwiseClosedAt 0 := by
  unfold PointwiseClosedAt
  decide +kernel

private theorem pointwise_closed_1 : PointwiseClosedAt 1 := by
  unfold PointwiseClosedAt
  decide +kernel

private theorem pointwise_closed_2 : PointwiseClosedAt 2 := by
  unfold PointwiseClosedAt
  decide +kernel

private theorem pointwise_closed_3 : PointwiseClosedAt 3 := by
  unfold PointwiseClosedAt
  decide +kernel

private theorem pointwise_closed (f g : TaD → TaX)
    (hf : PreservesAct f) (hg : PreservesAct g) :
    PreservesAct (fun d => adjoinedAct (f d) (g d)) := by
  have ha : ∀ a, PointwiseClosedAt a := by
    intro a
    fin_cases a
    · exact pointwise_closed_0
    · exact pointwise_closed_1
    · exact pointwise_closed_2
    · exact pointwise_closed_3
  have shape : finFunction (f 0) (f 1) (f 2) = f := by
    funext d
    fin_cases d <;> rfl
  have h := ha (f 0) (f 1) (f 2) g
  rw [shape] at h
  exact h hf hg

private def pointwiseAct (f g : TaD →◃ TaX) : TaD →◃ TaX :=
  ⟨fun d => f d ◃ g d, fun {a b} =>
    pointwise_closed f g (fun _ _ => f.map_act) (fun _ _ => g.map_act) a b⟩

/-- The pointwise rack of homomorphisms used to extend all mixed homomorphisms on the left. -/
private instance : Rack (TaD →◃ TaX) where
  act := pointwiseAct
  invAct := pointwiseAct
  self_distrib := by
    intro f g h
    exact DFunLike.ext _ _ fun c => @Shelf.self_distrib TaX _ (f c) (g c) (h c)
  left_inv f g := DFunLike.ext _ _ fun c => Rack.invAct_act_eq (f c) (g c)
  right_inv f g := DFunLike.ext _ _ fun c => Rack.act_invAct_eq (f c) (g c)

private def witnessFun (a b : TaT) (d : TaD) : TaX :=
  if a = 1 ∧ b = 1 then 3 else d.castSucc

private def witness : TaMixedHom TaT TaT TaD TaX :=
  ⟨witnessFun, ⟨by decide, by decide, by decide⟩⟩

/-- The witness cannot extend across the right bracketing. -/
private theorem witness_not_right {Q R : Type} [Rack Q] [Rack R]
    (q : TaRackTensor TaT TaD Q) (r : TaRackTensor TaT Q R)
    (g : R →◃ TaX) : restrictRight q r g ≠ witness := by
  intro h
  have agree (a b : TaT) (c : TaD) :
      g (r.pure.toFun a (q.pure.toFun b c)) = witnessFun a b c :=
    congrArg (fun f : TaMixedHom TaT TaT TaD TaX => f.val a b c) h
  let d : Q := q.pure.toFun 1 1 ◃ q.pure.toFun 0 0
  have eval (a : TaT) :
      g (r.pure.toFun a d) = witnessFun a 1 1 ◃ witnessFun a 0 0 := by
    dsimp only [d]
    rw [r.pure.map_right, g.map_act, agree, agree]
  have eval0 : g (r.pure.toFun 0 d) = (2 : TaX) :=
    (eval 0).trans (by decide)
  have eval1 : g (r.pure.toFun 1 d) = (0 : TaX) :=
    (eval 1).trans (by decide)
  have fixed := (g.comp (r.pure.left d)).map_act (x := (0 : TaT)) (y := (1 : TaT))
  change g (r.pure.toFun 1 d) = g (r.pure.toFun 0 d) ◃ g (r.pure.toFun 1 d) at fixed
  rw [eval0, eval1] at fixed
  exact (by decide : (0 : TaX) ≠ 2 ◃ 0) fixed

/-- The two finite hom-sets differ in cardinality. -/
private theorem right_hom_card_lt_left {P Q L R : Type} [Rack P] [Rack Q] [Rack L] [Rack R]
    (p : TaRackTensor TaT TaT P) (q : TaRackTensor TaT TaD Q)
    (l : TaRackTensor P TaD L) (r : TaRackTensor TaT Q R) :
    Nat.card (R →◃ TaX) < Nat.card (L →◃ TaX) := by
  let : Finite (R →◃ TaX) := Finite.of_injective _ (restrictRight_injective q r)
  let : Fintype (R →◃ TaX) := Fintype.ofFinite _
  let : Fintype (TaMixedHom TaT TaT TaD TaX) := Fintype.ofFinite _
  have strict := Fintype.card_lt_of_injective_of_notMem (restrictRight q r)
    (restrictRight_injective q r) (b := witness) (by
      rintro ⟨g, hg⟩
      exact witness_not_right q r g hg)
  let e : (L →◃ TaX) ≃ TaMixedHom TaT TaT TaD TaX :=
    Equiv.ofBijective _ ⟨restrictLeft_injective p l, restrictLeft_surjective p l (fun _ _ _ => rfl)⟩
  rw [Nat.card_congr e]
  simpa only [Nat.card_eq_fintype_card] using strict

/-- In fact, there is no surjective rack morphism from the right bracketing to the left. -/
private theorem no_surjective_right_to_left {P Q L R : Type} [Rack P] [Rack Q] [Rack L] [Rack R]
    (p : TaRackTensor TaT TaT P) (q : TaRackTensor TaT TaD Q)
    (l : TaRackTensor P TaD L) (r : TaRackTensor TaT Q R) (g : R →◃ L) :
    ¬ Function.Surjective g := by
  intro surj
  let : Finite (L →◃ TaX) := Finite.of_injective _ (restrictLeft_injective p l)
  let : Finite (R →◃ TaX) := Finite.of_injective _ (restrictRight_injective q r)
  have le := Nat.card_le_card_of_injective (fun h : L →◃ TaX => h.comp g) (by
    intro h k same
    apply DFunLike.ext
    intro x
    obtain ⟨y, rfl⟩ := surj x
    exact congrArg (fun f : R →◃ TaX => f y) same)
  exact (not_lt_of_ge le) (right_hom_card_lt_left p q l r)

private def taIdentityRack (kind : Bool) (S : Type) [Rack S] : TaObject kind where
  carrier := S
  rack := inferInstance
  unary := Equiv.refl S
  map_unary _ _ := rfl
  commute_unary _ _ := rfl
  unary_eq_id _ _ := rfl

private theorem taTensorUnaryIdentity {kind : Bool} {S T U : TaObject kind}
    (p : TaTensor S T U) (hs : ∀ x, S.unary x = x) : ∀ x, U.unary x = x := by
  let identity : TaHom U U := ⟨ShelfHom.id U.carrier, fun _ => rfl⟩
  let unary : TaHom U U := ⟨⟨U.unary, fun {a b} => U.map_unary a b⟩, fun _ => rfl⟩
  obtain ⟨_, _, unique⟩ := p.universal U p.pure
  have hu : ∀ a b, unary.val (p.pure.toFun a b) = p.pure.toFun a b := by
    intro a b
    exact (p.pure.unary_left a b).symm.trans (congrArg (fun a' => p.pure.toFun a' b) (hs a))
  have same : unary = identity := (unique unary hu).trans (unique identity (fun _ _ => rfl)).symm
  intro x
  exact congrArg (fun f : TaHom U U => f.val x) same

private def taForgetIdentityTensor {kind : Bool} {S T U : TaObject kind}
    (p : TaTensor S T U) (hs : ∀ x, S.unary x = x) (ht : ∀ y, T.unary y = y) :
    TaRackTensor S.carrier T.carrier U.carrier where
  pure := ⟨p.pure.toFun, p.pure.map_left, p.pure.map_right⟩
  universal Y _ f := by
    let object := taIdentityRack kind Y
    let bihom : TaBihom S T object :=
      ⟨f.toFun, f.map_left, f.map_right,
        fun a b => congrArg (fun a' => f.toFun a' b) (hs a),
        fun a b => congrArg (f.toFun a) (ht b)⟩
    obtain ⟨g, hg, unique⟩ := p.universal object bihom
    refine ⟨g.val, hg, ?_⟩
    intro k hk
    let lift : TaHom U object := ⟨k, fun x => congrArg k (taTensorUnaryIdentity p hs x)⟩
    exact congrArg Subtype.val (unique lift hk)

private theorem taNoAssociator (kind : Bool) : ¬ TaHasAssociator kind := by
  rintro ⟨tensor, α, bijective, _⟩
  let two := taIdentityRack kind TaT
  let three := taIdentityRack kind TaD
  let tt := tensor.tensor two two
  let td := tensor.tensor two three
  have htwo : ∀ x, two.unary x = x := fun _ => rfl
  have hthree : ∀ x, three.unary x = x := fun _ => rfl
  exact no_surjective_right_to_left
    (taForgetIdentityTensor tt htwo htwo)
    (taForgetIdentityTensor td htwo hthree)
    (taForgetIdentityTensor (tensor.tensor (tensor.obj two two) three)
      (taTensorUnaryIdentity tt htwo) hthree)
    (taForgetIdentityTensor (tensor.tensor two (tensor.obj two three))
      htwo (taTensorUnaryIdentity td htwo))
    (α two two three).val (bijective two two three).2

theorem wishpool_disproof : ¬ wishpool_target_prop :=
  taNoAssociator true
