import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_79149__k12

def unpack (packed width index : Nat) : Nat :=
  (packed >>> (width * index)) &&& ((1 <<< width) - 1)

def decodeNode (parentWidth width packed index : Nat) : Nat × Nat :=
  let entry := unpack packed width index
  (entry &&& ((1 <<< parentWidth) - 1), entry >>> parentWidth)

def treeBlock (start count : Nat) (check : Nat → Bool) : Bool :=
  (Nat.rec (motive := fun _ => Nat → Bool) (fun _ => true)
    (fun _ next i => check i && next (i + 1)) count) start

theorem treeBlock_at {start count i : Nat} {check : Nat → Bool}
    (h : treeBlock start count check = true) (lo : start ≤ i) (hi : i < start + count) :
    check i = true := by
  induction count generalizing start with
  | zero => omega
  | succ count ih =>
    change (check start && treeBlock (start + 1) count check) = true at h
    rcases Bool.and_eq_true_iff.mp h with ⟨here, rest⟩
    by_cases eq : i = start
    · simpa [eq] using here
    · exact ih rest (by omega) (by omega)

theorem treeBlock_merge {start left right : Nat} {check : Nat → Bool}
    (a : treeBlock start left check = true)
    (b : treeBlock (start + left) right check = true) :
    treeBlock start (left + right) check = true := by
  induction left generalizing start with
  | zero => simpa using b
  | succ left ih =>
    rw [Nat.succ_add]
    change (check start && treeBlock (start + 1) (left + right) check) = true
    change (check start && treeBlock (start + 1) left check) = true at a
    rcases Bool.and_eq_true_iff.mp a with ⟨here, rest⟩
    exact Bool.and_eq_true_iff.mpr ⟨here, ih rest (by
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using b)⟩

def rootWords (base : List Nat) (token : Nat) : List Nat :=
  List.rec (motive := fun _ => Nat → List Nat) (fun _ => [])
    (fun word _ next bits =>
      let tail := next (bits >>> 1)
      if bits &&& 1 == 0 then tail else word :: tail) base token

def rootState (base : List Nat) (fuel token : Nat) : (Nat × List Nat × List (Nat × Nat × Nat)) :=
  (fuel, rootWords base token, [])

def insertWord (w : Nat) (ws : List Nat) : List Nat :=
  List.rec [w] (fun a tail next => if w ≤ a then w :: a :: tail else a :: next) ws

def childState (mask token : Nat) (state : (Nat × List Nat × List (Nat × Nat × Nat))) : Option (Nat × List Nat × List (Nat × Nat × Nat)) :=
  let (fuel, ws, history) := state
  let keep := token % 4
  let op := (token / 4) % 3
  let a := token / (4 * 3 * 64)
  let b := (token / (4 * 3)) % 64
  if fuel == 0 || b ≥ ws.length || (if op == 2 then a != b || keep ≥ 2 else a ≥ b) then none
  else
    let x := ws.getD a 0
    let y := ws.getD b 0
    let w := if op == 0 then x &&& y else if op == 1 then x ||| y else mask ^^^ x
    if w == 0 || w == mask || ws.contains w then none
    else
      let rest := if keep.testBit 0 then ws else ws.erase x
      let rest := if op == 2 || keep.testBit 1 then rest else rest.erase y
      some (fuel - 1, insertWord w rest, (w, x, y) :: history)

def gateToken (a b op keep : Nat) : Nat := ((a * 64 + b) * 3 + op) * 4 + keep

def stockWord (mask : Nat) (stock : List Nat) (needed : List Nat) (word : Nat) : List Nat :=
  let v := word &&& mask
  if v == 0 || v == mask || stock.contains v || needed.contains v then needed
  else v :: needed

def recipeStart (mask : Nat) (stock words : List Nat) : List Nat :=
  (List.rec (motive := fun _ => List Nat → List Nat) id
    (fun word _ next seen => next (stockWord mask stock seen word)) words) []

def recipeClosure (mask : Nat) (stock : List Nat) (history : List (Nat × Nat × Nat))
    (start : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat → List Nat) id
    (fun (out, a, b) _ next seen =>
      next (if seen.contains (out &&& mask) then stockWord mask stock (stockWord mask stock seen a) b else seen))
    history start

def recipeNeeded (mask : Nat) (stock words : List Nat) (history : List (Nat × Nat × Nat)) :
    List Nat :=
  recipeClosure mask stock history (recipeStart mask stock words)

def maskFlat (mask word : Nat) : Bool :=
  let v := word &&& mask
  v == 0 || v == mask

def flatCount (mask : Nat) (words : List Nat) : Nat :=
  List.rec 0 (fun word _ count => if maskFlat mask word then count + 1 else count) words

def availableB (mask : Nat) (bank : List Nat) (w : Nat) : Bool :=
  w == 0 || w == mask || bank.contains w

def recipeGate (mask : Nat) (bank : List Nat) (w a b : Nat) : Bool :=
  availableB mask bank a &&
    ((w == mask ^^^ a) || (availableB mask bank b && (w == a &&& b || w == a ||| b)))

def replayRecipes (mask : Nat) (needed : List Nat) (recipes : List (Nat × Nat × Nat))
    (bank : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat → List Nat) (fun _ => [])
    (fun (w, a, b) _ next bank =>
      let v := w &&& mask
      if needed.contains v && !availableB mask bank v &&
          recipeGate mask bank v (a &&& mask) (b &&& mask) then
        v :: next (v :: bank)
      else next bank) recipes bank

def boundCloses (target : Nat) (state : (Nat × List Nat × List (Nat × Nat × Nat))) (bound : (Nat × List Nat × Nat × Nat)) : Bool :=
  let (mask, stock, lower, goal) := bound
  let (fuel, ws, history) := state
  (target &&& mask) == goal && goal != 0 && goal != mask &&
    (let remaining := fuel - flatCount mask ws
     if remaining < lower then
       let start := recipeStart mask stock ws
       if start.length + remaining < lower then
         let needed := recipeClosure mask stock history start
         if needed.length + remaining < lower then
           let replay := replayRecipes mask needed history.reverse stock
           (replay.length + remaining < lower) &&
             ws.all (fun w => availableB mask (replay ++ stock) (w &&& mask))
         else false
       else false
     else false)

def knownCloses (target : Nat) (bounds : List (Nat × List Nat × Nat × Nat)) (state : (Nat × List Nat × List (Nat × Nat × Nat))) : Bool :=
  List.rec false (fun bound _ later => boundCloses target state bound || later) bounds

def AvailableWord (mask : Nat) (bank : List Nat) (word : Nat) : Prop :=
  word = 0 ∨ word = mask ∨ word ∈ bank

def GateWord (mask : Nat) (bank : List Nat) (out : Nat) : Prop :=
  (∃ a, AvailableWord mask bank a ∧ out = mask ^^^ a) ∨
  (∃ a b, AvailableWord mask bank a ∧ AvailableWord mask bank b ∧
    (out = a &&& b ∨ out = a ||| b))

def WordBuilds (mask : Nat) (roots : List Nat) : List Nat → Prop
  | [] => True
  | w :: ws => GateWord mask roots w ∧ WordBuilds mask (w :: roots) ws

def Lower (mask : Nat) (roots : List Nat) (target : Nat) (minimum : Nat) : Prop :=
  ∀ values, WordBuilds mask roots values →
    AvailableWord mask (values ++ roots) target → minimum ≤ values.length

def Known (bounds : List (Nat × List Nat × Nat × Nat)) : Prop :=
  ∀ bound ∈ bounds, Lower bound.1 bound.2.1 bound.2.2.2 bound.2.2.1

theorem restrictWord (mask : Nat) (word : Nat) : word &&& mask &&& mask = word &&& mask := by
  simp

theorem projectGate {mask cut : Nat} (submask : mask &&& cut = cut)
    {roots : List Nat} {out : Nat} (gate : GateWord mask roots out) :
    GateWord cut (roots.map (· &&& cut)) (out &&& cut) := by
  have av {word : Nat} (ha : AvailableWord mask roots word) :
      AvailableWord cut (roots.map (· &&& cut)) (word &&& cut) := by
    rcases ha with rfl | rfl | hm
    · exact Or.inl (by simp)
    · exact Or.inr (Or.inl submask)
    · exact Or.inr (Or.inr (List.mem_map_of_mem hm))
  rcases gate with ⟨a, ha, rfl⟩ | ⟨a, b, ha, hb, eq | eq⟩
  · refine Or.inl ⟨a &&& cut, av ha, ?_⟩
    apply Nat.eq_of_testBit_eq
    intro i
    have cutAt := congrArg (fun n : Nat => n.testBit i) submask
    simp only [Nat.testBit_and, Nat.testBit_xor] at cutAt ⊢
    cases h : cut.testBit i
    · simp
    · simp [h] at cutAt
      simp [cutAt]
  · subst out
    refine Or.inr ⟨a &&& cut, b &&& cut, av ha, av hb, Or.inl ?_⟩
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_and]
    cases cut.testBit i <;> simp
  · subst out
    refine Or.inr ⟨a &&& cut, b &&& cut, av ha, av hb, Or.inr ?_⟩
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_and, Nat.testBit_or]
    cases cut.testBit i <;> simp

theorem projectBuilds {mask cut : Nat} (submask : mask &&& cut = cut)
    {roots values : List Nat} (builds : WordBuilds mask roots values) :
    WordBuilds cut (roots.map (· &&& cut)) (values.map (· &&& cut)) := by
  induction values generalizing roots with
  | nil => trivial
  | cons w ws ih =>
    exact ⟨projectGate submask builds.1, ih builds.2⟩

theorem availableWeaken {mask : Nat} {small big : List Nat} {w : Nat}
    (sub : ∀ x ∈ small, AvailableWord mask big x)
    (av : AvailableWord mask small w) : AvailableWord mask big w := by
  rcases av with rfl | rfl | h
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact sub w h

theorem gateWeaken {mask : Nat} {small big : List Nat} {out : Nat}
    (sub : ∀ x ∈ small, AvailableWord mask big x)
    (gate : GateWord mask small out) : GateWord mask big out := by
  rcases gate with ⟨a, ha, rfl⟩ | ⟨a, b, ha, hb, eq⟩
  · exact Or.inl ⟨a, availableWeaken sub ha, rfl⟩
  · exact Or.inr ⟨a, b, availableWeaken sub ha, availableWeaken sub hb, eq⟩

theorem extendKnown {bound : (Nat × List Nat × Nat × Nat)} {bounds : List (Nat × List Nat × Nat × Nat)}
    (old : Known bounds)
    (new : Lower bound.1 bound.2.1 bound.2.2.2 bound.2.2.1) :
    Known (bound :: bounds) := by
  intro x h
  rcases List.mem_cons.mp h with rfl | h
  · exact new
  · exact old _ h

def AgreesAt (i j : Nat) (word : Nat) : Prop :=
  word.testBit i = word.testBit j

theorem agreesAvailable {i j mask : Nat} {bank : List Nat} {word : Nat}
    (m : AgreesAt i j mask) (all : ∀ w ∈ bank, AgreesAt i j w)
    (av : AvailableWord mask bank word) : AgreesAt i j word := by
  rcases av with rfl | rfl | h
  · simp [AgreesAt]
  · exact m
  · exact all _ h

theorem agreesGate {i j mask : Nat} {bank : List Nat} {word : Nat}
    (m : AgreesAt i j mask) (all : ∀ w ∈ bank, AgreesAt i j w)
    (gate : GateWord mask bank word) : AgreesAt i j word := by
  rcases gate with ⟨a, ha, rfl⟩ | ⟨a, b, ha, hb, eq | eq⟩
  · simp only [AgreesAt, Nat.testBit_xor] at m ⊢
    rw [m, show a.testBit i = a.testBit j from agreesAvailable m all ha]
  · subst word
    simp only [AgreesAt, Nat.testBit_and]
    rw [show a.testBit i = a.testBit j from agreesAvailable m all ha,
      show b.testBit i = b.testBit j from agreesAvailable m all hb]
  · subst word
    simp only [AgreesAt, Nat.testBit_or]
    rw [show a.testBit i = a.testBit j from agreesAvailable m all ha,
      show b.testBit i = b.testBit j from agreesAvailable m all hb]

theorem agreesBuilds {i j mask : Nat} {roots values : List Nat} {word : Nat}
    (m : AgreesAt i j mask) (all : ∀ w ∈ roots, AgreesAt i j w)
    (builds : WordBuilds mask roots values)
    (av : AvailableWord mask (values ++ roots) word) : AgreesAt i j word := by
  induction values generalizing roots with
  | nil => exact agreesAvailable m all av
  | cons v vs ih =>
    have vg := agreesGate m all builds.1
    have hc : ∀ w ∈ v :: roots, AgreesAt i j w := by
      intro w h
      rcases List.mem_cons.mp h with rfl | mem
      · exact vg
      · exact all _ mem
    apply ih hc builds.2
    rcases av with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (by
        simpa [List.mem_append, List.mem_cons, or_assoc, or_left_comm] using h))

theorem buildsMap {m n : Nat} (f : Nat → Nat)
    (zero : f 0 = 0) (ones : f m = n)
    (invert : ∀ a, f (m ^^^ a) = n ^^^ f a)
    (meet : ∀ a b, f (a &&& b) = f a &&& f b)
    (join : ∀ a b, f (a ||| b) = f a ||| f b)
    {roots : List Nat} {bank : List Nat}
    (supply : ∀ v ∈ roots, AvailableWord n bank (f v))
    {values : List Nat} (h : WordBuilds m roots values) :
    WordBuilds n bank (values.map f) := by
  have av {bank roots : List Nat} {v : Nat}
      (src : ∀ v ∈ roots, AvailableWord n bank (f v))
      (h : AvailableWord m roots v) : AvailableWord n bank (f v) := by
    rcases h with rfl | rfl | hv
    · exact Or.inl zero
    · exact Or.inr (Or.inl ones)
    · exact src _ hv
  induction values generalizing roots bank with
  | nil => trivial
  | cons v vs ih =>
    refine ⟨?_, ih ?_ h.2⟩
    · rcases h.1 with ⟨a, ha, eq⟩ | ⟨a, b, ha, hb, eq | eq⟩
      · exact Or.inl ⟨f a, av supply ha, eq ▸ invert a⟩
      · exact Or.inr ⟨f a, f b, av supply ha, av supply hb, Or.inl (eq ▸ meet a b)⟩
      · exact Or.inr ⟨f a, f b, av supply ha, av supply hb, Or.inr (eq ▸ join a b)⟩
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hw
      · exact Or.inr (Or.inr List.mem_cons_self)
      · exact availableWeaken (fun x hx => Or.inr (Or.inr (List.mem_cons_of_mem _ hx))) (supply _ hw)

theorem lowerMap {m n : Nat} (f : Nat → Nat)
    (zero : f 0 = 0) (ones : f m = n)
    (invert : ∀ a, f (m ^^^ a) = n ^^^ f a)
    (meet : ∀ a b, f (a &&& b) = f a &&& f b)
    (join : ∀ a b, f (a ||| b) = f a ||| f b)
    {roots bank : List Nat} {goal : Nat} {minimum : Nat}
    (supply : ∀ v ∈ roots, AvailableWord n bank (f v))
    (bound : Lower n bank (f goal) minimum) :
    Lower m roots goal minimum := by
  intro values build hit
  suffices AvailableWord n (values.map f ++ bank) (f goal) by
    simpa using bound (values.map f) (buildsMap f zero ones invert meet join supply build) this
  rcases hit with rfl | rfl | mem
  · exact Or.inl zero
  · exact Or.inr (Or.inl ones)
  · rcases List.mem_append.mp mem with hv | hr
    · exact Or.inr (Or.inr (List.mem_append_left _ (List.mem_map_of_mem hv)))
    · exact availableWeaken (fun w hw => Or.inr (Or.inr (List.mem_append_right _ hw))) (supply _ hr)

theorem buildsWeaken {mask : Nat} {small big values : List Nat}
    (supply : ∀ w ∈ small, AvailableWord mask big w) (build : WordBuilds mask small values) :
    WordBuilds mask big values := by
  induction values generalizing small big with
  | nil => trivial
  | cons v vs ih =>
    refine ⟨gateWeaken supply build.1, ih ?_ build.2⟩
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact Or.inr (Or.inr List.mem_cons_self)
    · exact availableWeaken (fun x hx => Or.inr (Or.inr (List.mem_cons_of_mem _ hx))) (supply _ hw)

theorem gateBuildsIndex {mask : Nat} (bank values : List Nat)
    (legal : ∀ i, i < values.length →
      GateWord mask (bank ++ values.take i) (values.getD i 0)) :
    WordBuilds mask bank values := by
  induction values generalizing bank with
  | nil => trivial
  | cons v vs ih =>
    have first := legal 0 (by simp)
    have tail : ∀ i, i < vs.length →
        GateWord mask ((bank ++ [v]) ++ vs.take i) (vs.getD i 0) := by
      intro i hi
      simpa [List.take_succ_cons, List.append_assoc] using
        legal (i + 1) (by simpa using hi)
    refine ⟨by simpa using first, buildsWeaken ?_ (ih (bank ++ [v]) tail)⟩
    intro w mem
    exact Or.inr (Or.inr (by simpa [or_comm] using mem))

theorem lowerWeaken {mask goal minimum : Nat} {old new : List Nat}
    (lower : Lower mask old goal minimum) (supply : ∀ w ∈ new, AvailableWord mask old w) :
    Lower mask new goal minimum := by
  apply lowerMap id rfl rfl (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) supply
  exact lower

def properWord (mask word : Nat) : Prop := word ≠ 0 ∧ word ≠ mask

def binWord (isOr : Bool) (a b : Nat) : Nat :=
  if isOr then a ||| b else a &&& b

theorem binWord_comm (d : Bool) (a b : Nat) : binWord d a b = binWord d b a := by
  cases d <;> simp [binWord, Nat.land_comm, Nat.lor_comm]

variable {mask : Nat} {target : Nat}

def LiveWord (mask : Nat) (target : Nat) : Nat → Nat → Finset (Nat) → Prop
  | 0,t,S => t=0 ∧ S={target} ∧ properWord mask target
  | k+1,t,S =>
    (∃ (u : Nat) (U : Finset (Nat)) (a : Nat), t=u+1 ∧ S=insert a U ∧ properWord mask a ∧
      (mask ^^^ a) ∉ insert a U ∧ LiveWord mask target k u (insert ((mask ^^^ a)) U)) ∨
    (∃ (U : Finset (Nat)) (a b : Nat) (d : Bool), S=insert a (insert b U) ∧ properWord mask a ∧ properWord mask b ∧ a ≠ b ∧
      binWord d a b ∉ insert a (insert b U) ∧ LiveWord mask target k t (insert (binWord d a b) U))
theorem LiveWord.stop {target : Nat} (hp : properWord mask target) : LiveWord mask target 0 0 {target} := ⟨rfl,rfl,hp⟩
theorem LiveWord.unary {target : Nat} {k t : Nat} {U : Finset (Nat)} {a : Nat} (ha : properWord mask a)
    (hfresh : (mask ^^^ a) ∉ insert a U) (tail : LiveWord mask target k t (insert ((mask ^^^ a)) U)) :
    LiveWord mask target (k+1) (t+1) (insert a U) :=
  Or.inl ⟨t,U,a,rfl,rfl,ha,hfresh,tail⟩
theorem LiveWord.binary {target : Nat} {k t : Nat} {U : Finset (Nat)} {a b : Nat} {d : Bool}
    (ha : properWord mask a) (hb : properWord mask b) (hab : a ≠ b)
    (hfresh : binWord d a b ∉ insert a (insert b U)) (tail : LiveWord mask target k t (insert (binWord d a b) U)) :
    LiveWord mask target (k+1) t (insert a (insert b U)) :=
  Or.inr ⟨U,a,b,d,rfl,ha,hb,hab,hfresh,tail⟩
theorem LiveWord.ind {target : Nat} {motive : ∀ (k t : Nat) (S : Finset (Nat)), LiveWord mask target k t S → Prop}
    (stop : ∀ (hp : properWord mask target), motive 0 0 {target} (LiveWord.stop hp))
    (unary : ∀ {k t : Nat} {U : Finset (Nat)} {a : Nat} (ha : properWord mask a)
      (hfresh : (mask ^^^ a) ∉ insert a U) (tail : LiveWord mask target k t (insert ((mask ^^^ a)) U)),
      motive k t (insert ((mask ^^^ a)) U) tail → motive (k+1) (t+1) (insert a U) (LiveWord.unary ha hfresh tail))
    (binary : ∀ {k t : Nat} {U : Finset (Nat)} {a b : Nat} {d : Bool}
      (ha : properWord mask a) (hb : properWord mask b) (hab : a ≠ b)
      (hfresh : binWord d a b ∉ insert a (insert b U)) (tail : LiveWord mask target k t (insert (binWord d a b) U)),
      motive k t (insert (binWord d a b) U) tail →
      motive (k+1) t (insert a (insert b U)) (LiveWord.binary ha hb hab hfresh tail))
    {k t : Nat} {S : Finset (Nat)} (h : LiveWord mask target k t S) : motive k t S h := by
  induction k generalizing t S with
  | zero =>
    obtain ⟨rfl,rfl,hp⟩ := h
    exact stop hp
  | succ k ih =>
    rcases h with ⟨u,U,a,rfl,rfl,ha,hf,tail⟩ | ⟨U,a,b,d,rfl,ha,hb,hab,hf,tail⟩
    · exact unary ha hf tail (ih tail)
    · exact binary ha hb hab hf tail (ih tail)

theorem liveWordProper {k t S} (h : LiveWord mask target k t S) : ∀ a ∈ S, properWord mask a := by
  induction h using LiveWord.ind with
  | stop hp => simpa using hp
  | unary ha hf _ ih => simpa using And.intro ha (fun a h => ih a (Finset.mem_insert_of_mem h))
  | binary ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha,hb,fun a h => ih a (Finset.mem_insert_of_mem h)⟩

theorem liveWordSize {k t S} (h : LiveWord mask target k t S) : t ≤ k ∧ S.card+t ≤ k+1 := by
  induction h using LiveWord.ind with
  | stop hp => simp
  | @unary k t U a ha hf _ ih =>
    have hu : (mask ^^^ a) ∉ U := fun hm => hf (Finset.mem_insert_of_mem hm)
    rw [Finset.card_insert_of_notMem hu] at ih
    have hc := Finset.card_insert_le a U
    exact ⟨by omega,by omega⟩
  | @binary k t U a b d ha hb hab hf _ ih =>
    have hu : binWord d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    exact ⟨by omega,by omega⟩

def wordRep (mask : Nat) (ws : List Nat) (w : Nat) : Prop :=
  w ∈ ws ∨ ¬properWord mask w

def wordWitness (mask : Nat) (ws : List Nat) (w : Nat) : Prop :=
  (∃ a ∈ ws, properWord mask a ∧ w = mask ^^^ a) ∨
  ∃ d a b, a ∈ ws ∧ b ∈ ws ∧ properWord mask a ∧ properWord mask b ∧
    a ≠ b ∧ w = binWord d a b

theorem pullWord {w : List (Nat)} {z : Nat} {k t S} (h : LiveWord mask target k t S)
    (hz : wordRep mask w z ∨ wordWitness mask w z) (sub : ∀ a ∈ S, a ∈ w++[z]) :
    ∃ k' t' S', k' ≤ k+1 ∧ LiveWord mask target k' t' S' ∧ ∀ a ∈ S', a ∈ w := by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ w
    · refine ⟨k,t,S,by omega,h,?_⟩
      intro a ha
      have hu : a ∈ w ∨ a = z := by simpa using sub a ha
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp := liveWordProper h z hm
      rcases hz with hr | (⟨a,ha,hp',eq⟩ | ⟨d,a,b,ha,hb,pa,pb,hab,eq⟩)
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U := S.erase ((mask ^^^ a))
        have ht : LiveWord mask target k t (insert ((mask ^^^ a)) U) := by simpa [U,Finset.insert_erase hm] using h
        have hu : ∀ v ∈ U, v ∈ w := by
          intro v hv
          obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hv
          simpa [hne] using sub v hm
        have hf : (mask ^^^ a) ∉ insert a U := by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          · exact hw (hu _ u)
        exact ⟨_,_,_,Nat.le_refl _,LiveWord.unary hp' hf ht,by simpa using And.intro ha hu⟩
      · subst z
        let U := S.erase (binWord d a b)
        have ht : LiveWord mask target k t (insert (binWord d a b) U) := by simpa [U,Finset.insert_erase hm] using h
        have hu : ∀ v ∈ U, v ∈ w := by
          intro v hv
          obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hv
          simpa [hne] using sub v hm
        have hf : binWord d a b ∉ insert a (insert b U) := by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          rcases Finset.mem_insert.mp u with eq | u
          · exact hw (eq.symm ▸ hb)
          · exact hw (hu _ u)
        exact ⟨_,_,_,Nat.le_refl _,LiveWord.binary pa pb hab hf ht,by simpa using And.intro ha (And.intro hb hu)⟩
  · refine ⟨k,t,S,by omega,h,?_⟩
    intro a ha
    have hn : a ≠ z := fun hh => hm (hh ▸ ha)
    simpa [hn] using sub a ha

def Masked (mask word : Nat) : Prop := word &&& mask = word

theorem maskedAvailable {bank : List Nat} {word : Nat}
    (all : ∀ w ∈ bank, Masked mask w) (aw : AvailableWord mask bank word) :
    Masked mask word := by
  rcases aw with rfl | rfl | hw
  · simp [Masked]
  · simp [Masked]
  · exact all _ hw

theorem maskedGate {bank : List Nat} {out : Nat}
    (all : ∀ w ∈ bank, Masked mask w) (g : GateWord mask bank out) :
    Masked mask out := by
  rcases g with ⟨a, ha, rfl⟩ | ⟨a, b, ha, hb, ea | ea⟩
  · have h := projectGate (mask := mask) (cut := mask) (by simp)
      (roots := bank) (out := mask ^^^ a) (Or.inl ⟨a, ha, rfl⟩)
    have ma := maskedAvailable all ha
    unfold Masked at ma ⊢
    apply Nat.eq_of_testBit_eq
    intro i
    have bit := congrArg (fun n : Nat => n.testBit i) ma
    simp only [Nat.testBit_and, Nat.testBit_xor] at bit ⊢
    cases hm : mask.testBit i <;> simp_all
  · subst out
    have ma := maskedAvailable all ha
    have mb := maskedAvailable all hb
    simp only [Masked] at ma mb ⊢
    rw [Nat.land_assoc, mb]
  · subst out
    have ma := maskedAvailable all ha
    have mb := maskedAvailable all hb
    unfold Masked at ma mb ⊢
    apply Nat.eq_of_testBit_eq
    intro i
    have bitA := congrArg (fun n : Nat => n.testBit i) ma
    have bitB := congrArg (fun n : Nat => n.testBit i) mb
    simp only [Nat.testBit_and, Nat.testBit_or] at bitA bitB ⊢
    cases hm : mask.testBit i <;> simp_all

def binaryWitness (mask : Nat) (bank : List Nat) (out : Nat) : Prop :=
  ∃ d a b, a ∈ bank ∧ b ∈ bank ∧ properWord mask a ∧ properWord mask b ∧
    a ≠ b ∧ out = binWord d a b

theorem classifyBinary {bank : List Nat}
    (all : ∀ w ∈ bank, Masked mask w) (d : Bool) {a b : Nat}
    (ha : AvailableWord mask bank a) (hb : AvailableWord mask bank b) :
    wordRep mask bank (binWord d a b) ∨ binaryWitness mask bank (binWord d a b) := by
  have c0 : wordRep mask bank 0 := Or.inr fun h => h.1 rfl
  have cm : wordRep mask bank mask := Or.inr fun h => h.2 rfl
  have classify {w : Nat} (hw : AvailableWord mask bank w) :
      w = 0 ∨ w = mask ∨ w ∈ bank ∧ properWord mask w := by
    by_cases zh : w = 0
    · exact Or.inl zh
    by_cases mh : w = mask
    · exact Or.inr (Or.inl mh)
    exact Or.inr (Or.inr ⟨(hw.resolve_left zh).resolve_left mh, zh, mh⟩)
  have ma : a &&& mask = a := maskedAvailable all ha
  have mb : b &&& mask = b := maskedAvailable all hb
  have absorbA : a ||| mask = mask := by
    apply Nat.eq_of_testBit_eq
    intro i
    have h := congrArg (fun n : Nat => n.testBit i) ma
    simp only [Nat.testBit_and, Nat.testBit_or] at h ⊢
    cases hm : mask.testBit i <;> simp_all
  have absorbB : b ||| mask = mask := by
    apply Nat.eq_of_testBit_eq
    intro i
    have h := congrArg (fun n : Nat => n.testBit i) mb
    simp only [Nat.testBit_and, Nat.testBit_or] at h ⊢
    cases hm : mask.testBit i <;> simp_all
  rcases classify ha with rfl | hma | ⟨ha', pa⟩
  · rw [binWord_comm]
    cases d
    · exact Or.inl (by simpa [binWord] using c0)
    · rcases hb with hz | hm | hv
      · exact Or.inl (by simpa [binWord, hz] using c0)
      · exact Or.inl (by simpa [binWord, hm] using cm)
      · exact Or.inl (by simpa [binWord, wordRep] using
          (Or.inl hv : wordRep mask bank b))
  · rw [hma, binWord_comm]
    cases d
    · rcases hb with hz | hm | hv
      · exact Or.inl (by simpa [binWord, hz] using c0)
      · exact Or.inl (by simpa [binWord, hm] using cm)
      · exact Or.inl (by simpa [binWord, mb, wordRep] using
          (Or.inl hv : wordRep mask bank b))
    · exact Or.inl (by simpa [binWord, absorbB] using cm)
  rcases classify hb with rfl | hmb | ⟨hb', pb⟩
  · cases d
    · exact Or.inl (by simpa [binWord] using c0)
    · exact Or.inl (by simpa [binWord, wordRep] using
        (Or.inl ha' : wordRep mask bank a))
  · rw [hmb]
    cases d
    · exact Or.inl (by simpa [binWord, ma, wordRep] using
        (Or.inl ha' : wordRep mask bank a))
    · exact Or.inl (by simpa [binWord, absorbA] using cm)
  by_cases eq : a = b
  · subst b
    cases d <;> exact Or.inl (by simpa [binWord, wordRep] using
      (Or.inl ha' : wordRep mask bank a))
  exact Or.inr ⟨d, a, b, ha', hb', pa, pb, eq, rfl⟩

theorem classifyWord {bank : List Nat} {out : Nat}
    (all : ∀ w ∈ bank, Masked mask w) (gate : GateWord mask bank out) :
    wordRep mask bank out ∨ wordWitness mask bank out := by
  have c0 : wordRep mask bank 0 := Or.inr fun h => h.1 rfl
  have cm : wordRep mask bank mask := Or.inr fun h => h.2 rfl
  have classify {w : Nat} (hw : AvailableWord mask bank w) :
      w = 0 ∨ w = mask ∨ w ∈ bank ∧ properWord mask w := by
    by_cases zh : w = 0
    · exact Or.inl zh
    by_cases mh : w = mask
    · exact Or.inr (Or.inl mh)
    exact Or.inr (Or.inr ⟨(hw.resolve_left zh).resolve_left mh, zh, mh⟩)
  rcases gate with ⟨a, ha, rfl⟩ | ⟨a, b, ha, hb, h | h⟩
  · rcases classify ha with rfl | hma | ⟨hm, hp⟩
    · exact Or.inl (by simpa using cm)
    · exact Or.inl (by simpa [hma] using c0)
    · exact Or.inr (Or.inl ⟨a, hm, hp, rfl⟩)
  · subst out; exact (classifyBinary all false ha hb).imp id Or.inr
  · subst out; exact (classifyBinary all true ha hb).imp id Or.inr

theorem extractWordLive {roots values : List Nat}
    (all : ∀ w ∈ roots, Masked mask w) (builds : WordBuilds mask roots values)
    (hit : AvailableWord mask (values ++ roots) target) (p : properWord mask target) :
    ∃ k t S, k ≤ values.length ∧ LiveWord mask target k t S ∧ ∀ w ∈ S, w ∈ roots := by
  have hm := (hit.resolve_left p.1).resolve_left p.2
  induction values generalizing roots with
  | nil =>
    exact ⟨0, 0, {target}, Nat.zero_le _, LiveWord.stop p, by simpa using hm⟩
  | cons w ws ih =>
    have next : ∀ v ∈ w :: roots, Masked mask v := by
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact maskedGate all builds.1
      · exact all _ hv
    have ht : AvailableWord mask (ws ++ w :: roots) target := by
      exact Or.inr (Or.inr (by simpa [List.mem_append, List.mem_cons, or_assoc, or_left_comm] using hm))
    obtain ⟨k, t, S, hk, live, sub⟩ :=
      ih next builds.2 ht ((ht.resolve_left p.1).resolve_left p.2)
    have available : ∀ v ∈ S, v ∈ roots ++ [w] := by
      intro v h
      simpa [or_comm] using sub v h
    obtain ⟨k', t', S', hk', hl, hsub⟩ := pullWord live (classifyWord all builds.1) available
    exact ⟨k', t', S', by simp only [List.length_cons]; omega, hl, hsub⟩

theorem insertWordMem {x w : Nat} {ws : List Nat} :
    x ∈ insertWord w ws ↔ x = w ∨ x ∈ ws := by
  induction ws with
  | nil => simp [insertWord]
  | cons a tail ih =>
    change x ∈ (if w ≤ a then w :: a :: tail else a :: insertWord w tail) ↔ _
    split <;> simp [ih, or_assoc, or_left_comm]

theorem insertWordNodup {w : Nat} {ws : List Nat} (nd : ws.Nodup) (fresh : w ∉ ws) :
    (insertWord w ws).Nodup := by
  induction ws with
  | nil => simp [insertWord]
  | cons a tail ih =>
    change (if w ≤ a then w :: a :: tail else a :: insertWord w tail).Nodup
    split
    · exact List.nodup_cons.mpr ⟨fresh, nd⟩
    have hn := List.nodup_cons.mp nd
    have hnot : w ≠ a ∧ w ∉ tail := by simpa using fresh
    exact List.nodup_cons.mpr ⟨by simp [insertWordMem, hnot.1.symm, hn.1], ih hn.2 hnot.2⟩

theorem insertWordSet (w : Nat) (ws : List Nat) :
    (insertWord w ws).toFinset = insert w ws.toFinset := by
  ext x
  simp [insertWordMem]

theorem eraseWordSet {ws : List Nat} (nd : ws.Nodup) (w : Nat) :
    (ws.erase w).toFinset = ws.toFinset.erase w := by
  ext x
  simp [nd.mem_erase_iff, and_comm]

theorem gateTokenFields {a b op keep : Nat} (hb : b < 64) (ho : op < 3) (hk : keep < 4) :
    gateToken a b op keep % 4 = keep ∧
    gateToken a b op keep / 4 % 3 = op ∧
    gateToken a b op keep / (4 * 3 * 64) = a ∧
    gateToken a b op keep / (4 * 3) % 64 = b := by
  unfold gateToken
  omega

def keepWord (save : Bool) (w : Nat) (ws : List Nat) : List Nat :=
  if save then ws else ws.erase w

theorem keepNodup {ws : List Nat} (nd : ws.Nodup) (save : Bool) (w : Nat) :
    (keepWord save w ws).Nodup := by
  cases save
  · exact nd.erase _
  · exact nd

theorem keepSubset (save : Bool) (w : Nat) (ws : List Nat) :
    ∀ v ∈ keepWord save w ws, v ∈ ws := by
  cases save
  · exact fun _ h => List.mem_of_mem_erase h
  · exact fun _ h => h

theorem keepSet {ws : List Nat} (nd : ws.Nodup) {w : Nat} {U : Finset Nat}
    (eq : ws.toFinset = insert w U) :
    (keepWord (decide (w ∈ U)) w ws).toFinset = U := by
  by_cases hw : w ∈ U
  · simp [keepWord, hw, eq, Finset.insert_eq_of_mem hw]
  · simp [keepWord, hw, eraseWordSet nd, eq]

theorem keepPairSet {ws : List Nat} (nd : ws.Nodup) {a b : Nat} {U : Finset Nat}
    (ab : a ≠ b) (eq : ws.toFinset = insert a (insert b U)) :
    (keepWord (decide (b ∈ U)) b (keepWord (decide (a ∈ U)) a ws)).toFinset = U := by
  have x : decide (a ∈ insert b U) = decide (a ∈ U) := by simp [ab]
  have h := keepSet nd eq
  rw [x] at h
  exact keepSet (keepNodup nd _ _) h

theorem getWord {ws : List Nat} {x : Nat} (h : x ∈ ws) :
    ws.getD (ws.idxOf x) 0 = x := by
  have inb := List.idxOf_lt_length_iff.mpr h
  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem inb] using
    List.getElem_idxOf inb

theorem unaryChild {mask fuel a : Nat} {ws : List Nat}
    {history : List (Nat × Nat × Nat)} {x : Nat} {keep : Nat}
    (ha : a < ws.length) (ha64 : a < 64) (hf : fuel ≠ 0) (hk : keep < 2)
    (hx : ws.getD a 0 = x) (p : properWord mask (mask ^^^ x)) (fresh : mask ^^^ x ∉ ws) :
    childState mask (gateToken a a 2 keep) (fuel, ws, history) =
      some (fuel - 1, insertWord (mask ^^^ x) (keepWord (keep.testBit 0) x ws),
        (mask ^^^ x, x, x) :: history) := by
  obtain ⟨ke, op, aa, bb⟩ := gateTokenFields (a := a) ha64 (by decide : 2 < 3) (by omega : keep < 4)
  simp only [childState, ke, op, aa, bb, hx]
  simp [hf, Nat.not_le_of_lt ha, Nat.not_le_of_lt hk, p.1, p.2, fresh, keepWord]

theorem binaryChild {mask fuel a b : Nat} {ws : List Nat}
    {history : List (Nat × Nat × Nat)} {x y : Nat} {keep : Nat}
    (d : Bool) (hab : a < b) (hb : b < ws.length) (hb64 : b < 64)
    (hf : fuel ≠ 0) (hk : keep < 4)
    (hx : ws.getD a 0 = x) (hy : ws.getD b 0 = y)
    (p : properWord mask (binWord d x y)) (fresh : binWord d x y ∉ ws) :
    childState mask (gateToken a b (if d then 1 else 0) keep) (fuel, ws, history) =
      some (fuel - 1, insertWord (binWord d x y)
        (keepWord (keep.testBit 1) y (keepWord (keep.testBit 0) x ws)),
        (binWord d x y, x, y) :: history) := by
  have oh : (if d then 1 else 0) < 3 := by cases d <;> decide
  obtain ⟨ke, op, aa, bb⟩ := gateTokenFields (a := a) hb64 oh hk
  simp only [childState, ke, op, aa, bb, hx, hy]
  cases d <;>
    simp_all [Nat.not_le_of_lt hab, Nat.not_le_of_lt hb, keepWord, binWord, properWord]

def WordViable (mask : Nat) (target : Nat) (state : (Nat × List Nat × List (Nat × Nat × Nat))) : Prop :=
  state.2.1.Nodup ∧ ∃ k t, k ≤ state.1 ∧ LiveWord mask target k t state.2.1.toFinset

def HasChild (mask : Nat) (state child : (Nat × List Nat × List (Nat × Nat × Nat))) : Prop :=
  ∃ a b op keep, a < state.2.1.length ∧
    ((a = b ∧ op = 2 ∧ keep < 2) ∨
      (a < b ∧ b < state.2.1.length ∧ op < 2 ∧ keep < 4)) ∧
    childState mask (gateToken a b op keep) state = some child

theorem unaryProgress {mask fuel k t : Nat} {x target : Nat} {U : Finset Nat} {ws : List Nat}
    {history : List (Nat × Nat × Nat)}
    (nd : ws.Nodup) (wide : ws.length ≤ 64) (hk : k + 1 ≤ fuel)
    (he : ws.toFinset = insert x U) (fresh : mask ^^^ x ∉ insert x U)
    (tail : LiveWord mask target k t (insert (mask ^^^ x) U)) :
    ∃ child, HasChild mask (fuel, ws, history) child ∧ WordViable mask target child := by
  let a := ws.idxOf x
  have xm : x ∈ ws := by
    rw [← List.mem_toFinset, he]
    simp
  have ha : a < ws.length := List.idxOf_lt_length_iff.mpr xm
  have hx : ws.getD a 0 = x := getWord xm
  have p := liveWordProper tail (mask ^^^ x) (Finset.mem_insert_self _ _)
  let save := decide (x ∈ U)
  let keep := if save then 1 else 0
  have keepLt : keep < 2 := by dsimp [keep]; split <;> decide
  have keepBit : keep.testBit 0 = save := by
    unfold keep
    cases save <;> decide
  have fn : mask ^^^ x ∉ ws := by simpa [← List.mem_toFinset, he] using fresh
  let rest := keepWord save x ws
  let child : (Nat × List Nat × List (Nat × Nat × Nat)) := (fuel - 1, insertWord (mask ^^^ x) rest, (mask ^^^ x, x, x) :: history)
  refine ⟨child, ⟨a, a, 2, keep, ha, Or.inl ⟨rfl, rfl, keepLt⟩, ?_⟩, ?_⟩
  · have eq := unaryChild (fuel := fuel) (history := history) ha (by omega) (by omega) keepLt hx p fn
    rw [keepBit] at eq
    exact eq
  · refine ⟨insertWordNodup (keepNodup nd save x) (fun h => fn (keepSubset save x ws _ h)),
      k, t, by change k ≤ fuel - 1; omega, ?_⟩
    change LiveWord mask target k t (insertWord (mask ^^^ x) rest).toFinset
    rw [insertWordSet, keepSet nd he]
    exact tail

theorem binaryProgress {mask fuel k t : Nat} {x y target : Nat} {d : Bool} {U : Finset Nat}
    {ws : List Nat} {history : List (Nat × Nat × Nat)}
    (nd : ws.Nodup) (wide : ws.length ≤ 64) (hk : k + 1 ≤ fuel)
    (he : ws.toFinset = insert x (insert y U)) (xy : x ≠ y)
    (ordered : ws.idxOf x < ws.idxOf y) (fresh : binWord d x y ∉ insert x (insert y U))
    (tail : LiveWord mask target k t (insert (binWord d x y) U)) :
    ∃ child, HasChild mask (fuel, ws, history) child ∧ WordViable mask target child := by
  let a := ws.idxOf x
  let b := ws.idxOf y
  have xm : x ∈ ws := by rw [← List.mem_toFinset, he]; simp
  have ym : y ∈ ws := by rw [← List.mem_toFinset, he]; simp
  have ha : a < ws.length := List.idxOf_lt_length_iff.mpr xm
  have hb : b < ws.length := List.idxOf_lt_length_iff.mpr ym
  have hab : a < b := ordered
  have hx : ws.getD a 0 = x := getWord xm
  have hy : ws.getD b 0 = y := getWord ym
  let v := binWord d x y
  have p := liveWordProper tail v (Finset.mem_insert_self _ _)
  let saveX := decide (x ∈ U)
  let saveY := decide (y ∈ U)
  let keep := (if saveX then 1 else 0) + (if saveY then 2 else 0)
  have fields : keep < 4 ∧ keep.testBit 0 = saveX ∧ keep.testBit 1 = saveY := by
    unfold keep
    cases saveX <;> cases saveY <;> decide
  obtain ⟨keepLt, bx, by'⟩ := fields
  have fn : v ∉ ws := by simpa [← List.mem_toFinset, he] using fresh
  let rest := keepWord saveY y (keepWord saveX x ws)
  let child : (Nat × List Nat × List (Nat × Nat × Nat)) := (fuel - 1, insertWord v rest, (v, x, y) :: history)
  refine ⟨child, ⟨a, b, if d then 1 else 0, keep, ha, Or.inr ⟨hab, hb, ?_, keepLt⟩, ?_⟩, ?_⟩
  · cases d <;> decide
  · have eq := binaryChild (fuel := fuel) (history := history) d hab hb (by omega) (by omega) keepLt hx hy p fn
    rw [bx, by'] at eq
    exact eq
  · refine ⟨insertWordNodup (keepNodup (keepNodup nd saveX x) saveY y)
      (fun h => fn (keepSubset saveX x ws _ (keepSubset saveY y _ _ h))), k, t, by change k ≤ fuel - 1; omega, ?_⟩
    change LiveWord mask target k t (insertWord v rest).toFinset
    rw [insertWordSet, keepPairSet nd xy he]
    exact tail

theorem wordProgress {mask : Nat} {target : Nat} {state : (Nat × List Nat × List (Nat × Nat × Nat))}
    (width : state.2.1.length ≤ 64) (h : WordViable mask target state) :
    target ∈ state.2.1 ∨ ∃ child, HasChild mask state child ∧ WordViable mask target child := by
  obtain ⟨fuel, ws, history⟩ := state
  obtain ⟨nd, k, t, cap, live⟩ := h
  cases k with
  | zero =>
    obtain ⟨_, eq, _⟩ := live
    left
    change ws.toFinset = {target} at eq
    rw [← List.mem_toFinset, eq]
    simp
  | succ k =>
    right
    rcases live with ⟨u,U,x,_,eq,px,fresh,tail⟩ | ⟨U,x,y,d,eq,px,py,xy,fresh,tail⟩
    · exact unaryProgress nd width cap eq fresh tail
    have xm : x ∈ ws := by rw [← List.mem_toFinset, eq]; simp
    have ym : y ∈ ws := by rw [← List.mem_toFinset, eq]; simp
    have diff : ws.idxOf x ≠ ws.idxOf y := by
      intro same
      apply xy
      rw [← getWord xm, same, getWord ym]
    by_cases h : ws.idxOf x < ws.idxOf y
    · exact binaryProgress nd width cap eq xy h fresh tail
    · have eq' : ws.toFinset = insert y (insert x U) := by rw [eq, Finset.insert_comm]
      have fresh' : binWord d y x ∉ insert y (insert x U) := by
        rw [binWord_comm d y x, Finset.insert_comm]; exact fresh
      have tail' : LiveWord mask target k t (insert (binWord d y x) U) := by
        rw [binWord_comm d y x]; exact tail
      exact binaryProgress nd width cap eq' xy.symm (by omega) fresh' tail'

theorem rootWordSublist (base : List Nat) (token : Nat) : (rootWords base token).Sublist base := by
  induction base generalizing token with
  | nil => exact List.Sublist.slnil
  | cons w ws ih =>
    change (if token &&& 1 == 0 then rootWords ws (token >>> 1)
      else w :: rootWords ws (token >>> 1)).Sublist (w :: ws)
    split
    · exact (ih _).cons _
    · exact (ih _).cons₂ _

theorem rootToken (base : List Nat) (S : Finset Nat) :
    ∃ token < 2 ^ base.length, (rootWords base token).toFinset = base.toFinset ∩ S := by
  induction base with
  | nil => exact ⟨0, by simp, by simp [rootWords]⟩
  | cons w ws ih =>
    obtain ⟨token, htoken, ih⟩ := ih
    let bit : Nat := if w ∈ S then 1 else 0
    have hbit : bit < 2 := by dsimp [bit]; split <;> decide
    let code := 2 * token + bit
    have low : code &&& 1 = bit := by
      rw [show (1 : Nat) = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
      dsimp [code]
      omega
    have high : code >>> 1 = token := by
      rw [Nat.shiftRight_eq_div_pow]
      change code / 2 = token
      dsimp [code]
      omega
    refine ⟨code, ?_, ?_⟩
    · simp only [List.length_cons, pow_succ]
      dsimp [code]
      omega
    · change (if code &&& 1 == 0 then rootWords ws (code >>> 1)
        else w :: rootWords ws (code >>> 1)).toFinset = _
      rw [low, high]
      by_cases hw : w ∈ S
      · simp [bit, hw, ih]
      · simp [bit, hw, ih]

theorem liveAgrees {i j k t : Nat} {S : Finset Nat}
    (h : LiveWord mask target k t S) (m : AgreesAt i j mask)
    (all : ∀ w ∈ S, AgreesAt i j w) : AgreesAt i j target := by
  induction h using LiveWord.ind with
  | stop => exact all _ (Finset.mem_singleton_self _)
  | @unary k t U a pa fresh tail ih =>
    apply ih
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · simp only [AgreesAt, Nat.testBit_xor]
      rw [show mask.testBit i = mask.testBit j from m,
        show a.testBit i = a.testBit j from all a (Finset.mem_insert_self _ _)]
    · exact all _ (Finset.mem_insert_of_mem hw)
  | @binary k t U a b d pa pb ab fresh tail ih =>
    apply ih
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · have aa : a.testBit i = a.testBit j := all a (Finset.mem_insert_self _ _)
      have bb : b.testBit i = b.testBit j := all b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      cases d <;> simp [AgreesAt, binWord, Nat.testBit_and, Nat.testBit_or, aa, bb]
    · exact all _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hw))

theorem positiveInMask {i : Nat} (mt : Masked mask target) (ht : target.testBit i = true) :
    mask.testBit i = true := by
  have h := congrArg (fun n : Nat => n.testBit i) mt
  simpa [Nat.testBit_and, ht] using h

variable {rows : Nat}

def fullMask (rows : Nat) : Nat := 2 ^ rows - 1

theorem toNatMasked (v : BitVec rows) : Masked (fullMask rows) v.toNat := by
  unfold Masked fullMask
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt v.isLt]

theorem notNat (v : BitVec rows) : (~~~v).toNat = fullMask rows ^^^ v.toNat := by
  rw [← BitVec.xor_allOnes, BitVec.toNat_xor, Nat.xor_comm, BitVec.toNat_allOnes]
  rfl

theorem gateOfAvailable {bank : List Nat} {w : Nat}
    (av : AvailableWord mask bank w) : GateWord mask bank w :=
  Or.inr ⟨w, 0, av, Or.inl rfl, Or.inr (by simp)⟩

theorem toNatAvailable (bank : List (BitVec rows)) (i : Nat) :
    AvailableWord (fullMask rows) (bank.map BitVec.toNat) (bank.getD i 0).toNat := by
  rw [List.getD_eq_getElem?_getD]
  cases h : bank[i]? with
  | none => exact Or.inl rfl
  | some a => exact Or.inr (Or.inr (List.mem_map_of_mem (List.mem_of_getElem? h)))

def buildable (m g : Nat) : Nat → Finset (Nat) → Prop
  | 0, s => g ∈ s
  | n+1, s => buildable m g n s ∨
    (∃ a ∈ s, buildable m g n (insert (m ^^^ a) s)) ∨
    (∃ a ∈ s, ∃ b ∈ s, ∃ d, buildable m g n (insert (binWord d a b) s))

theorem supplyPool {m g : Nat} {n s q} (sub : s ⊆ q) (h : buildable m g n s) : buildable m g n q := by
  induction n generalizing s q with
  | zero => exact sub h
  | succ n ih =>
    rcases h with h | ⟨a,ha,h⟩ | ⟨a,ha,b,hb,d,h⟩
    · exact Or.inl (ih sub h)
    · exact Or.inr (Or.inl ⟨a,sub ha,ih (Finset.insert_subset_insert _ sub) h⟩)
    · exact Or.inr (Or.inr ⟨a,sub ha,b,sub hb,d,ih (Finset.insert_subset_insert _ sub) h⟩)

theorem supplyMore {m g : Nat} {n l s} (le : n ≤ l) (h : buildable m g n s) : buildable m g l s := by
  induction le with
  | refl => exact h
  | step _ ih => exact Or.inl ih

abbrev maskedFlat (m a : Nat) : Prop := a &&& m = 0 ∨ a &&& m = m

def flatSet (m : Nat) (s : Finset (Nat)) := s.filter (maskedFlat m)
def visibleWords (m : Nat) (s : Finset (Nat)) := s.image fun w => w &&& m

theorem flIns {m a : Nat} {s : Finset (Nat)} (ha : a ∉ s) :
    (flatSet m (insert a s)).card = (flatSet m s).card + (if maskedFlat m a then 1 else 0) := by
  by_cases f : maskedFlat m a <;> simp [flatSet,Finset.filter_insert,f,ha]

theorem flLe (m a : Nat) (s : Finset (Nat)) :
    (flatSet m (insert a s)).card ≤ (flatSet m s).card + (if maskedFlat m a then 1 else 0) := by
  by_cases old : a ∈ s
  · rw [Finset.insert_eq_of_mem old]
    omega
  · rw [flIns old]

theorem prIns (m a : Nat) (s : Finset (Nat)) :
    visibleWords m (insert a s) = insert (a &&& m) (visibleWords m s) := Finset.image_insert ..

theorem cofNot {mask m : Nat} (sub : mask &&& m = m) (a : Nat) :
    (mask ^^^ a) &&& m = m ^^^ (a &&& m) := by
  apply Nat.eq_of_testBit_eq
  intro i
  have h := congrArg (fun w : Nat => w.testBit i) sub
  simp only [Nat.testBit_and, Nat.testBit_xor] at h ⊢
  cases he : m.testBit i
  · simp
  · have hm : mask.testBit i = true := by simpa [he] using h
    simp [hm]

theorem cofBinary (m a b : Nat) (d : Bool) :
    binWord d a b &&& m = binWord d (a &&& m) (b &&& m) := by
  apply Nat.eq_of_testBit_eq
  intro i
  cases d <;> simp only [binWord, Bool.false_eq_true, ite_false, ite_true, Nat.testBit_and, Nat.testBit_or] <;>
    cases m.testBit i <;> simp

theorem flNot {mask m : Nat} (sub : mask &&& m = m) (a : Nat) :
    maskedFlat m (mask ^^^ a) ↔ maskedFlat m a := by
  unfold maskedFlat
  rw [cofNot sub]
  constructor <;> intro h
  · rcases h with h | h
    · right
      have hh := congrArg (fun v => m ^^^ v) h
      simpa [← Nat.xor_assoc] using hh
    · left
      have hh := congrArg (fun v => m ^^^ v) h
      simpa [← Nat.xor_assoc] using hh
  · rcases h with h | h <;> simp [h]

theorem flBoth {m a b : Nat} {d : Bool} (ha : maskedFlat m a) (hb : maskedFlat m b) :
    maskedFlat m (binWord d a b) := by
  unfold maskedFlat at *
  rw [cofBinary]
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> cases d <;>
    simp [binWord, ha, hb]

theorem simpleBin {m a b : Nat} {d : Bool} (h : maskedFlat m a ∨ maskedFlat m b) :
    binWord d a b &&& m = 0 ∨ binWord d a b &&& m = m ∨
      binWord d a b &&& m = a &&& m ∨ binWord d a b &&& m = b &&& m := by
  rw [cofBinary]
  have top1 (x : Nat) : m &&& (x &&& m) = x &&& m := by
    rw [Nat.land_comm x m, ← Nat.land_assoc]
    simp
  have top2 (x : Nat) : m ||| (x &&& m) = m := by
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_or, Nat.testBit_and]
    cases x.testBit i <;> cases m.testBit i <;> rfl
  have right1 (x : Nat) : (x &&& m) &&& m = x &&& m := restrictWord m x
  have right2 (x : Nat) : (x &&& m) ||| m = m := by rw [Nat.lor_comm, top2]
  rcases h with (ha|ha)|(hb|hb) <;> cases d <;>
    simp [binWord, *, top1, top2, right1, right2]

def projectedStock (m : Nat) (s : Finset (Nat)) := insert 0 (insert m (visibleWords m s))

theorem maskedBuild {goal : Nat} {k t s} (run : LiveWord mask goal k t s) (m : Nat) (submask : mask &&& m = m) (properGoal : ¬ maskedFlat m goal) :
    ∃ n, n+(flatSet m s).card ≤ k ∧ buildable m (goal &&& m) n (projectedStock m s) := by
  induction run using LiveWord.ind with
  | stop =>
    refine ⟨0,?_,?_⟩
    · simp only [flatSet, Finset.filter_singleton, properGoal, ite_false, Finset.card_empty,
        Nat.add_zero, Nat.le_refl]
    · change goal &&& m ∈ projectedStock m {goal}
      simp [projectedStock,visibleWords]
  | @unary k t u a pa fresh tail ih =>
    obtain ⟨n,cap,built⟩ := ih
    have nn : (mask ^^^ a) ∉ u := fun h => fresh (Finset.mem_insert_of_mem h)
    rw [flIns nn] at cap
    have card := flLe m a u
    have old : a &&& m ∈ projectedStock m (insert a u) := by simp [projectedStock,prIns]
    have sub : projectedStock m u ⊆ projectedStock m (insert a u) := by
      exact Finset.insert_subset_insert _ (Finset.insert_subset_insert _ (Finset.image_subset_image (Finset.subset_insert ..)))
    by_cases f : maskedFlat m a
    · have ff := (flNot submask a).mpr f
      simp only [f,ff,ite_true] at cap card
      refine ⟨n,by omega,supplyPool ?_ built⟩
      intro w hw
      simp only [projectedStock,prIns,Finset.mem_insert] at hw ⊢
      rcases hw with rfl|rfl|rfl|h
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · rcases ff with e|e
        · exact Or.inl e
        · exact Or.inr (Or.inl e)
      · exact Or.inr (Or.inr (Or.inr h))
    · have nf := mt (flNot submask a).mp f
      simp only [f,nf,ite_false] at cap card
      refine ⟨n+1,by omega,Or.inr (Or.inl ⟨_,old,supplyPool ?_ built⟩)⟩
      intro w hw
      simp only [projectedStock,prIns,Finset.mem_insert] at hw ⊢
      rw [cofNot submask] at hw
      tauto
  | @binary k t u a b d pa pb ab fresh tail ih =>
    let v := binWord d a b
    obtain ⟨n,cap,built⟩ := ih
    have nn : v ∉ u := fun h => fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    change n+(flatSet m (insert v u)).card ≤ k at cap
    rw [flIns nn] at cap
    have ca := flLe m a (insert b u)
    have cb := flLe m b u
    by_cases simple : maskedFlat m a ∨ maskedFlat m b
    · have budget : n + (flatSet m (insert a (insert b u))).card ≤ k+1 := by
        by_cases fa : maskedFlat m a <;> by_cases fb : maskedFlat m b <;>
          simp only [fa,fb,ite_true,ite_false] at ca cb simple
        all_goals first | have vf : maskedFlat m v := flBoth fa fb; simp only [vf,ite_true] at cap; omega | omega | tauto
      refine ⟨n,budget,supplyPool ?_ built⟩
      intro w hw
      simp only [projectedStock,prIns,Finset.mem_insert] at hw ⊢
      rcases hw with e|e|e|e
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
      · subst w
        have cases := simpleBin (d := d) simple
        tauto
      · tauto
    · have fa : ¬maskedFlat m a := fun h => simple (Or.inl h)
      have fb : ¬maskedFlat m b := fun h => simple (Or.inr h)
      simp only [fa,fb,ite_false] at ca cb
      refine ⟨n+1,by omega,Or.inr (Or.inr ⟨a &&& m,?_,b &&& m,?_,d,supplyPool ?_ built⟩)⟩
      · simp [projectedStock,prIns]
      · simp [projectedStock,prIns]
      · intro w hw
        simp only [projectedStock,prIns,Finset.mem_insert] at hw ⊢
        rw [cofBinary] at hw
        tauto

theorem availableB_spec {mask : Nat} {bank : List Nat} {v : Nat} :
    availableB mask bank v = true ↔ AvailableWord mask bank v := by
  simp [availableB, AvailableWord, or_assoc]

theorem recipeGate_spec {mask : Nat} {bank : List Nat} {v a b : Nat}
    (h : recipeGate mask bank v a b = true) : GateWord mask bank v := by
  simp only [recipeGate, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, availableB_spec] at h
  rcases h with ⟨ha, first | ⟨hb, second⟩⟩
  · exact Or.inl ⟨a, ha, first⟩
  · exact Or.inr ⟨a, b, ha, hb, second⟩

theorem replayRecipesBuilds (mask : Nat) (needed : List Nat) (recipes : List (Nat × Nat × Nat))
    (bank : List Nat) : WordBuilds mask bank (replayRecipes mask needed recipes bank) := by
  induction recipes generalizing bank with
  | nil => trivial
  | cons recipe recipes ih =>
    obtain ⟨w, a, b⟩ := recipe
    change WordBuilds mask bank
      (if needed.contains (w &&& mask) && !availableB mask bank (w &&& mask) &&
          recipeGate mask bank (w &&& mask) (a &&& mask) (b &&& mask) then
        (w &&& mask) :: replayRecipes mask needed recipes ((w &&& mask) :: bank)
      else replayRecipes mask needed recipes bank)
    split
    · rename_i yes
      exact ⟨recipeGate_spec (Bool.and_eq_true_iff.mp yes).2, ih _⟩
    · exact ih _

theorem flatCountCard (mask : Nat) {words : List Nat} (nodup : words.Nodup) :
    flatCount mask words = (flatSet mask words.toFinset).card := by
  induction words with
  | nil => rfl
  | cons w ws ih =>
    have nd := List.nodup_cons.mp nodup
    have fresh : w ∉ ws.toFinset := by simpa using nd.1
    have bool : maskFlat mask w = true ↔ maskedFlat mask w := by
      simp [maskFlat, maskedFlat]
    change (if maskFlat mask w then flatCount mask ws + 1 else flatCount mask ws) = _
    rw [List.toFinset_cons, flIns fresh, ih nd.2]
    by_cases h : maskedFlat mask w
    · simp [h, bool.mpr h]
    · have no : maskFlat mask w = false := Bool.eq_false_iff.mpr (fun ht => h (bool.mp ht))
      simp [h, no]

theorem buildsAppend {mask : Nat} {roots first second : List Nat}
    (left : WordBuilds mask roots first)
    (right : WordBuilds mask (first ++ roots) second) :
    WordBuilds mask roots (first ++ second) := by
  induction first generalizing roots with
  | nil => exact right
  | cons w ws ih =>
    refine ⟨left.1, ih left.2 ?_⟩
    have same (bank other vals : List Nat) (perm : bank.Perm other)
        (h : WordBuilds mask bank vals) : WordBuilds mask other vals := by
      induction vals generalizing bank other with
      | nil => trivial
      | cons v vs ih =>
        exact ⟨gateWeaken (fun x hx => Or.inr (Or.inr (perm.mem_iff.mp hx))) h.1,
          ih _ _ (perm.cons v) h.2⟩
    exact same _ _ _ (List.perm_middle (a := w) (l₁ := ws) (l₂ := roots)).symm right

theorem buildableWords {mask goal n : Nat} {pool : Finset Nat} {bank : List Nat}
    (h : buildable mask goal n pool) (supply : ∀ w ∈ pool, AvailableWord mask bank w) :
    ∃ values, values.length ≤ n ∧ WordBuilds mask bank values ∧
      AvailableWord mask (values ++ bank) goal := by
  induction n generalizing pool bank with
  | zero => exact ⟨[], Nat.le_refl _, trivial, supply _ h⟩
  | succ n ih =>
    have add {w : Nat} (g : GateWord mask bank w)
        (tail : buildable mask goal n (insert w pool)) :
        ∃ values, values.length ≤ n+1 ∧ WordBuilds mask bank values ∧
          AvailableWord mask (values ++ bank) goal := by
      have growing : ∀ v ∈ insert w pool, AvailableWord mask (w :: bank) v := by
        intro v hv
        rcases Finset.mem_insert.mp hv with rfl | hv
        · exact Or.inr (Or.inr List.mem_cons_self)
        · exact availableWeaken (fun _ hh => Or.inr (Or.inr (List.mem_cons_of_mem _ hh))) (supply _ hv)
      obtain ⟨values, budget, build, hit⟩ := ih tail growing
      refine ⟨w :: values, by simp only [List.length_cons]; omega, ⟨g, build⟩, ?_⟩
      rcases hit with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (by simp only [List.mem_append, List.mem_cons] at *; tauto))
    rcases h with h | ⟨a, ha, h⟩ | ⟨a, ha, b, hb, d, h⟩
    · obtain ⟨values, cap, build, hit⟩ := ih h supply
      exact ⟨values, by omega, build, hit⟩
    · exact add (Or.inl ⟨a, supply a ha, rfl⟩) h
    · apply add (w := binWord d a b) ?_ h
      exact Or.inr ⟨a, b, supply a ha, supply b hb, by cases d <;> simp [binWord]⟩

theorem boundClosesSound {state : (Nat × List Nat × List (Nat × Nat × Nat))} {bound : (Nat × List Nat × Nat × Nat)}
    (known : Lower bound.1 bound.2.1 bound.2.2.2 bound.2.2.1)
    (submask : mask &&& bound.1 = bound.1)
    (viable : WordViable mask target state) :
    boundCloses target state bound = false := by
  obtain ⟨fuel, ws, history⟩ := state
  obtain ⟨cut, stock, minimum, goal⟩ := bound
  obtain ⟨nd, k, t, steps, live⟩ := viable
  change k ≤ fuel at steps
  change LiveWord mask target k t ws.toFinset at live
  apply Bool.eq_false_iff.mpr
  intro hc
  let replay := replayRecipes cut (recipeNeeded cut stock ws history) history.reverse stock
  change ((target &&& cut) == goal && goal != 0 && goal != cut &&
    (if fuel - flatCount cut ws < minimum then
      if (recipeStart cut stock ws).length + (fuel - flatCount cut ws) < minimum then
        if (recipeNeeded cut stock ws history).length + (fuel - flatCount cut ws) < minimum then
          (replay.length + (fuel - flatCount cut ws) < minimum) &&
            ws.all (fun w => availableB cut (replay ++ stock) (w &&& cut))
        else false
      else false
    else false)) = true at hc
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hc
  obtain ⟨⟨⟨goalEq, nonzero⟩, nonflat⟩, scan⟩ := hc
  split at scan <;> try contradiction
  split at scan <;> try contradiction
  split at scan <;> try contradiction
  rcases Bool.and_eq_true_iff.mp scan with ⟨length, sources⟩
  simp only [decide_eq_true_eq] at length
  have pn : ¬maskedFlat cut target := by simpa [maskedFlat, goalEq] using And.intro nonzero nonflat
  obtain ⟨n, hn, build⟩ := maskedBuild live cut submask pn
  rw [← flatCountCard cut nd] at hn
  change n + flatCount cut ws ≤ k at hn
  have supply : ∀ w ∈ projectedStock cut ws.toFinset, AvailableWord cut (replay ++ stock) w := by
    intro w hw
    simp only [projectedStock, visibleWords, Finset.mem_insert, Finset.mem_image,
      List.mem_toFinset] at hw
    rcases hw with rfl | rfl | ⟨v, hv, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact availableB_spec.mp (List.all_eq_true.mp sources v hv)
  obtain ⟨ys, hy, built, avail⟩ := buildableWords build supply
  have both := buildsAppend (replayRecipesBuilds cut _ history.reverse stock) built
  have hit : AvailableWord cut ((replay ++ ys) ++ stock) goal := by
    rw [← goalEq]
    exact availableWeaken (fun v hv => Or.inr (Or.inr (by
      simpa [List.mem_append, or_assoc, or_left_comm, or_comm] using hv))) avail
  have enough := known (replay ++ ys) both hit
  simp only [List.length_append] at enough
  omega

theorem knownClosesSound {bounds : List (Nat × List Nat × Nat × Nat)} {state : (Nat × List Nat × List (Nat × Nat × Nat))}
    (known : Known bounds) (submask : ∀ b ∈ bounds, mask &&& b.1 = b.1)
    (viable : WordViable mask target state) :
    knownCloses target bounds state = false := by
  induction bounds with
  | nil => rfl
  | cons bound bounds ih =>
    change (boundCloses target state bound || knownCloses target bounds state) = false
    rw [boundClosesSound (known _ List.mem_cons_self) (submask _ List.mem_cons_self) viable]
    exact ih (fun b hb => known b (List.mem_cons_of_mem _ hb))
      (fun b hb => submask b (List.mem_cons_of_mem _ hb))

def encodePoint (f : (Fin rows → Bool)) : BitVec rows :=
  (BitVec.ofBoolListLE (List.ofFn f)).cast List.length_ofFn

theorem encodeBit (f : (Fin rows → Bool)) (i : Fin rows) :
    (encodePoint f).getLsbD i.val = f i := by
  simp only [encodePoint, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE,
    List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp [i.isLt]

theorem encodeNot (f : (Fin rows → Bool)) : encodePoint (fun j => !f j) = ~~~encodePoint f := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_not, encodeBit f ⟨i, hi⟩, encodeBit _ ⟨i, hi⟩]
  simp [hi]

theorem encodeAnd (a b : (Fin rows → Bool)) :
    encodePoint (fun i => a i && b i) = encodePoint a &&& encodePoint b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and, encodeBit a ⟨i, hi⟩, encodeBit b ⟨i, hi⟩, encodeBit _ ⟨i, hi⟩]

theorem encodeOr (a b : (Fin rows → Bool)) :
    encodePoint (fun i => a i || b i) = encodePoint a ||| encodePoint b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_or, encodeBit a ⟨i, hi⟩, encodeBit b ⟨i, hi⟩, encodeBit _ ⟨i, hi⟩]

def pointWord (f : (Fin rows → Bool)) : Nat := (encodePoint f).toNat

def relabel (sourceIndex : Fin rows → Fin rows) (word : Nat) : Nat :=
  pointWord fun i => word.testBit (sourceIndex i).val

theorem maskBit {i : Nat} (hi : i < rows) : (fullMask rows).testBit i = true := by
  simp [fullMask, Nat.testBit_two_pow_sub_one, hi]

theorem pointZero : pointWord (fun _ : Fin rows => false) = 0 := by
  have eq : encodePoint (fun _ : Fin rows => false) = 0 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [encodeBit _ ⟨i, hi⟩]
    simp
  simp [pointWord, eq]

theorem relabelZero (sourceIndex : Fin rows → Fin rows) : relabel sourceIndex 0 = 0 := by
  simpa [relabel] using (pointZero (rows := rows))

theorem relabelMask (sourceIndex : Fin rows → Fin rows) : relabel sourceIndex (fullMask rows) = fullMask rows := by
  have all : (fun i => (fullMask rows).testBit (sourceIndex i).val) = fun _ => true := by
    funext i
    exact maskBit (sourceIndex i).isLt
  have bits : encodePoint (fun _ : Fin rows => true) = BitVec.allOnes rows := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [encodeBit _ ⟨i, hi⟩]
    simp [hi]
  simp [relabel, all, pointWord, bits, fullMask]

theorem relabelNot (sourceIndex : Fin rows → Fin rows) (a : Nat) :
    relabel sourceIndex (fullMask rows ^^^ a) = fullMask rows ^^^ relabel sourceIndex a := by
  have eq : (fun i => (fullMask rows ^^^ a).testBit (sourceIndex i).val) =
      fun i => !a.testBit (sourceIndex i).val := by
    funext i
    simp [Nat.testBit_xor, maskBit (sourceIndex i).isLt]
  simp only [relabel, eq, pointWord, encodeNot, notNat]

theorem relabelAnd (sourceIndex : Fin rows → Fin rows) (a b : Nat) :
    relabel sourceIndex (a &&& b) = relabel sourceIndex a &&& relabel sourceIndex b := by
  simp only [relabel, Nat.testBit_and, pointWord, encodeAnd, BitVec.toNat_and]

theorem relabelOr (sourceIndex : Fin rows → Fin rows) (a b : Nat) :
    relabel sourceIndex (a ||| b) = relabel sourceIndex a ||| relabel sourceIndex b := by
  simp only [relabel, Nat.testBit_or, pointWord, encodeOr, BitVec.toNat_or]

theorem lowerRelabel (sourceIndex : Fin rows → Fin rows) {bank roots : List Nat}
    {src dst : Nat} {minimum : Nat}
    (old : Lower (fullMask rows) bank src minimum)
    (goal : relabel sourceIndex dst = src)
    (supply : ∀ w ∈ roots, AvailableWord (fullMask rows) bank (relabel sourceIndex w)) :
    Lower (fullMask rows) roots dst minimum := by
  apply lowerMap (relabel sourceIndex) (relabelZero sourceIndex) (relabelMask sourceIndex)
    (relabelNot sourceIndex) (relabelAnd sourceIndex) (relabelOr sourceIndex) supply
  rw [goal]
  exact old

theorem relabelXor (sourceIndex : Fin rows → Fin rows) (a b : Nat) :
    relabel sourceIndex (a ^^^ b) = relabel sourceIndex a ^^^ relabel sourceIndex b := by
  have eq : encodePoint (fun i => (a ^^^ b).testBit (sourceIndex i).val) =
      encodePoint (fun i => a.testBit (sourceIndex i).val) ^^^
      encodePoint (fun i => b.testBit (sourceIndex i).val) := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_xor, encodeBit _ ⟨i, hi⟩, encodeBit _ ⟨i, hi⟩, encodeBit _ ⟨i, hi⟩]
    exact Nat.testBit_xor ..
  simpa only [relabel, pointWord, BitVec.toNat_xor] using congrArg BitVec.toNat eq

theorem lowerRelabelMasked (sourceIndex : Fin rows → Fin rows)
    {oldMask newMask : Nat} {bank roots : List Nat} {src dst : Nat} {minimum : Nat}
    (old : Lower oldMask bank src minimum)
    (masks : relabel sourceIndex newMask = oldMask)
    (goal : relabel sourceIndex dst = src)
    (supply : ∀ w ∈ roots, AvailableWord oldMask bank (relabel sourceIndex w)) :
    Lower newMask roots dst minimum := by
  apply lowerMap (relabel sourceIndex) (relabelZero sourceIndex) masks
    (fun w => by rw [relabelXor, masks]) (relabelAnd sourceIndex) (relabelOr sourceIndex) supply
  rwa [goal]

theorem extendKnownRelabel (sourceIndex : Fin rows → Fin rows) {bounds : List (Nat × List Nat × Nat × Nat)}
    {source destination : (Nat × List Nat × Nat × Nat)} (old : Known bounds) (mem : source ∈ bounds)
    (budget : destination.2.2.1 = source.2.2.1)
    (masks : relabel sourceIndex destination.1 = source.1)
    (goal : relabel sourceIndex destination.2.2.2 = source.2.2.2)
    (supply : ∀ w ∈ destination.2.1,
      AvailableWord source.1 source.2.1 (relabel sourceIndex w)) :
    Known (destination :: bounds) := by
  apply extendKnown old
  rw [budget]
  exact lowerRelabelMasked sourceIndex (old _ mem) masks goal supply

theorem relabelToNatBound (sourceIndex : Fin rows → Fin rows) (word : Nat) :
    Masked (fullMask rows) (relabel sourceIndex word) := toNatMasked _

theorem relabelBit (sourceIndex : Fin rows → Fin rows) (word : Nat) (i : Fin rows) :
    (relabel sourceIndex word).testBit i.val = word.testBit (sourceIndex i).val :=
  encodeBit _ i

theorem relabelOutside (sourceIndex : Fin rows → Fin rows) (word i : Nat) (h : rows ≤ i) :
    (relabel sourceIndex word).testBit i = false := by
  apply Nat.testBit_lt_two_pow
  exact Nat.lt_of_lt_of_le (show (encodePoint _).toNat < 2 ^ rows from BitVec.isLt _)
    (Nat.pow_le_pow_right (by decide) h)

theorem relabelInj (sourceIndex : Fin rows → Fin rows) (onto : Function.Surjective sourceIndex)
    {a b : Nat} (ba : Masked (fullMask rows) a) (bb : Masked (fullMask rows) b)
    (eq : relabel sourceIndex a = relabel sourceIndex b) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases inside : i < rows
  · obtain ⟨j, h⟩ := onto ⟨i, inside⟩
    have bit := congrArg (fun w : Nat => w.testBit j.val) eq
    simpa only [relabelBit, h] using bit
  · have ea := congrArg (fun w : Nat => w.testBit i) ba
    have eb := congrArg (fun w : Nat => w.testBit i) bb
    simp only [Nat.testBit_and, fullMask, Nat.testBit_two_pow_sub_one, inside, decide_false,
      Bool.and_false] at ea eb
    rw [← ea, ← eb]

theorem kw_step (goal : Nat) (D D' : Finset Nat) (u v w : ℕ) (c : ℕ → ℕ → Bool) (f : ℕ → ℕ → ℕ)
    (hu : u ∈ D) (hv : v ∈ D) (huv : u ≠ v) (huD : u ∉ D') (hvD : v ∉ D')
    (hsub : ∀ x ∈ D', x ≠ w → x ∈ D)
    (hf : ∀ e i, goal.testBit e = true → goal.testBit i = false →
      f e i ∈ D' ∧ (f e i).testBit e = true ∧ (f e i).testBit i = false)
    (hr : ∀ e i e' i', goal.testBit e = true → goal.testBit e' = true → goal.testBit i = false → goal.testBit i' = false → f e i = f e' i' → f e i' = f e i)
    (hcu : ∀ e i, w.testBit e = true → w.testBit i = false → c e i = true →
      u.testBit e = true ∧ u.testBit i = false)
    (hcv : ∀ e i, w.testBit e = true → w.testBit i = false → c e i = false →
      v.testBit e = true ∧ v.testBit i = false)
    (hc : ∀ e i e' i', c e i = c e' i' → c e i' = c e i) :
    ∃ g : ℕ → ℕ → ℕ,
      (∀ e i, goal.testBit e = true → goal.testBit i = false →
        g e i ∈ D ∧ (g e i).testBit e = true ∧ (g e i).testBit i = false) ∧
      (∀ e i e' i', goal.testBit e = true → goal.testBit e' = true → goal.testBit i = false → goal.testBit i' = false → g e i = g e' i' → g e i' = g e i) := by
  have hg : ∀ e i, goal.testBit e = true → goal.testBit i = false → f e i = w →
      ((if f e i = w then (cond (c e i) u v) else f e i) = u ∧ c e i = true) ∨
      ((if f e i = w then (cond (c e i) u v) else f e i) = v ∧ c e i = false) := by
    intro e i _ _ h
    rw [ite_eq_left (h)]
    cases c e i
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
  refine ⟨fun e i => if f e i = w then (cond (c e i) u v) else f e i, ?_, ?_⟩
  · intro e i he hi
    obtain ⟨h1, h2, h3⟩ := hf e i he hi
    show (if f e i = w then (cond (c e i) u v) else f e i) ∈ D ∧
      (if f e i = w then (cond (c e i) u v) else f e i).testBit e = true ∧
      (if f e i = w then (cond (c e i) u v) else f e i).testBit i = false
    by_cases hw : f e i = w
    · rw [hw] at h2 h3
      rcases hg e i he hi hw with ⟨hx, hcc⟩ | ⟨hx, hcc⟩
      · rw [hx]; exact ⟨hu, hcu e i h2 h3 hcc⟩
      · rw [hx]; exact ⟨hv, hcv e i h2 h3 hcc⟩
    · rw [ite_eq_right (hw)]; exact ⟨hsub _ h1 hw, h2, h3⟩
  · intro e i e' i' he he' hi hi' heq
    show (if f e i' = w then (cond (c e i') u v) else f e i') =
      (if f e i = w then (cond (c e i) u v) else f e i)
    have heq' : (if f e i = w then (cond (c e i) u v) else f e i) =
      (if f e' i' = w then (cond (c e' i') u v) else f e' i') := heq
    by_cases h1 : f e i = w
    · by_cases h2 : f e' i' = w
      · have h3 : f e i' = w := (hr e i e' i' he he' hi hi' (h1.trans h2.symm)).trans h1
        have hcc : c e i = c e' i' := by
          rcases hg e i he hi h1 with ⟨hx, hx'⟩ | ⟨hx, hx'⟩ <;>
            rcases hg e' i' he' hi' h2 with ⟨hy, hy'⟩ | ⟨hy, hy'⟩
          · rw [hx', hy']
          · exact absurd (hx.symm.trans (heq'.trans hy)) huv
          · exact absurd (hy.symm.trans (heq'.symm.trans hx)) huv
          · rw [hx', hy']
        rw [ite_eq_left (h3), ite_eq_left (h1), hc e i e' i' hcc]
      · exfalso
        rw [ite_eq_right (h2)] at heq'
        have hm := (hf e' i' he' hi').1
        rcases hg e i he hi h1 with ⟨hx, _⟩ | ⟨hx, _⟩
        · exact huD (by rw [← hx, heq']; exact hm)
        · exact hvD (by rw [← hx, heq']; exact hm)
    · by_cases h2 : f e' i' = w
      · exfalso
        rw [ite_eq_right (h1)] at heq'
        have hm := (hf e i he hi).1
        rcases hg e' i' he' hi' h2 with ⟨hx, _⟩ | ⟨hx, _⟩
        · exact huD (by rw [← hx, ← heq']; exact hm)
        · exact hvD (by rw [← hx, ← heq']; exact hm)
      · have h1n : (if f e i = w then (cond (c e i) u v) else f e i) = f e i := ite_eq_right h1
        have h2n : (if f e' i' = w then (cond (c e' i') u v) else f e' i') = f e' i' := ite_eq_right h2
        rw [h1n, h2n] at heq'
        have h3 := hr e i e' i' he he' hi hi' heq'
        have h3n : ¬ f e i' = w := by rw [h3]; exact h1
        rw [h1n, ite_eq_right (h3n)]
        exact h3

theorem and_cu (u v e i : ℕ) (h1 : (u &&& v).testBit e = true) (_h2 : (u &&& v).testBit i = false)
    (h3 : (!(u.testBit i)) = true) : u.testBit e = true ∧ u.testBit i = false := by
  rw [Nat.testBit_and] at h1
  cases hue : u.testBit e <;> cases hui : u.testBit i <;> simp_all

theorem and_cv (u v e i : ℕ) (h1 : (u &&& v).testBit e = true) (h2 : (u &&& v).testBit i = false)
    (h3 : (!(u.testBit i)) = false) : v.testBit e = true ∧ v.testBit i = false := by
  rw [Nat.testBit_and] at h1 h2
  cases hue : u.testBit e <;> cases hui : u.testBit i <;> simp_all

theorem or_cu (u v e i : ℕ) (_h1 : (u ||| v).testBit e = true) (h2 : (u ||| v).testBit i = false)
    (h3 : u.testBit e = true) : u.testBit e = true ∧ u.testBit i = false := by
  rw [Nat.testBit_or] at h2
  cases hue : u.testBit e <;> cases hui : u.testBit i <;> simp_all

theorem or_cv (u v e i : ℕ) (h1 : (u ||| v).testBit e = true) (h2 : (u ||| v).testBit i = false)
    (h3 : u.testBit e = false) : v.testBit e = true ∧ v.testBit i = false := by
  rw [Nat.testBit_or] at h1 h2
  cases hue : u.testBit e <;> cases hui : u.testBit i <;> simp_all

def KWPartition (goal : Nat) (ws : Finset Nat) : Prop :=
  ∃ f : Nat → Nat → Nat,
    (∀ e i, goal.testBit e = true → goal.testBit i = false →
      f e i ∈ ws ∧ (f e i).testBit e = true ∧ (f e i).testBit i = false) ∧
    (∀ e i e' i', goal.testBit e = true → goal.testBit e' = true →
      goal.testBit i = false → goal.testBit i' = false → f e i = f e' i' → f e i' = f e i)

theorem kwFromLive {mask goal : Nat} {k : Nat} {S : Finset Nat}
    (live : LiveWord mask goal k 0 S) (tight : S.card = k + 1) : KWPartition goal S := by
  induction k generalizing S with
  | zero =>
    obtain ⟨_, eq, _⟩ := live
    subst S
    exact ⟨fun _ _ => goal, fun _ _ hp hn => ⟨by simp, hp, hn⟩, fun _ _ _ _ _ _ _ _ _ => rfl⟩
  | succ k ih =>
    rcases live with ⟨u, U, a, eq, _⟩ | ⟨U, a, b, op, rfl, pa, pb, ab, fresh, tail⟩
    · omega
    let w := binWord op a b
    have wU : w ∉ U := fun h => fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have wA : w ≠ a := fun eq => fresh (Finset.mem_insert.mpr (Or.inl eq))
    have wB : w ≠ b := fun eq => fresh (Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl eq)))
    have tailSize := (liveWordSize tail).2
    change (insert w U).card + 0 ≤ k + 1 at tailSize
    rw [Finset.card_insert_of_notMem wU] at tailSize
    have paCard := Finset.card_insert_le a (insert b U)
    have pbCard := Finset.card_insert_le b U
    have aU : a ∉ U := by
      intro h
      rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem h)] at tight
      omega
    have bU : b ∉ U := by
      intro h
      rw [Finset.insert_eq_of_mem h] at tight
      have := Finset.card_insert_le a U
      omega
    obtain ⟨f, hf, hr⟩ := ih tail (by
      change (insert w U).card = k + 1
      rw [Finset.card_insert_of_notMem wU]
      omega)
    have keepA : a ∉ insert w U := by simp [wA.symm, aU]
    have keepB : b ∉ insert w U := by simp [wB.symm, bU]
    have other : ∀ x ∈ insert w U, x ≠ w → x ∈ insert a (insert b U) := by
      intro x hx hn
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ((Finset.mem_insert.mp hx).resolve_left hn))
    have ha : a ∈ insert a (insert b U) := Finset.mem_insert_self ..
    have hb : b ∈ insert a (insert b U) := Finset.mem_insert_of_mem (Finset.mem_insert_self ..)
    cases op
    · exact kw_step goal _ _ a b w (fun _ i => !(a.testBit i)) f ha hb ab keepA keepB other hf hr
        (fun e i h1 h2 h3 => and_cu a b e i h1 h2 h3) (fun e i h1 h2 h3 => and_cv a b e i h1 h2 h3)
        (fun _ _ _ _ h => h.symm)
    · exact kw_step goal _ _ a b w (fun e _ => a.testBit e) f ha hb ab keepA keepB other hf hr
        (fun e i h1 h2 h3 => or_cu a b e i h1 h2 h3) (fun e i h1 h2 h3 => or_cv a b e i h1 h2 h3)
        (fun _ _ _ _ _ => rfl)

theorem liveDirected {mask goal : Nat} {k : Nat} {S : Finset Nat}
    (live : LiveWord mask goal k 0 S) {p n : Nat}
    (hp : goal.testBit p = true) (hn : goal.testBit n = false) :
    ∃ w ∈ S, w.testBit p = true ∧ w.testBit n = false := by
  induction k generalizing S with
  | zero =>
    obtain ⟨_,rfl,_⟩ := live
    exact ⟨goal, by simp, hp, hn⟩
  | succ k ih =>
    rcases live with ⟨u, U, a, ueq, _⟩ | ⟨U,a,b,op,rfl,pa,pb,ab,fresh,tail⟩
    · omega
    obtain ⟨w, hw, wp, wn⟩ := ih tail
    rcases Finset.mem_insert.mp hw with eq | hU
    · subst w
      cases op
      · by_cases ha : a.testBit n = false
        · exact ⟨a, Finset.mem_insert_self .., and_cu a b p n wp wn (by simp [ha])⟩
        · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..),
            and_cv a b p n wp wn (by cases h : a.testBit n <;> simp_all)⟩
      · by_cases ha : a.testBit p = true
        · exact ⟨a, Finset.mem_insert_self .., or_cu a b p n wp wn ha⟩
        · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..),
            or_cv a b p n wp wn (by cases h : a.testBit p <;> simp_all)⟩
    · exact ⟨w, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hU),wp,wn⟩

namespace PackedRect

theorem tb4095 (i : ℕ) : (4095 : ℕ).testBit i = decide (i < 12) := by
  have e : (4095 : ℕ) = 2 ^ 12 - 1 := by norm_num
  rw [e, Nat.testBit_two_pow_sub_one]

def tb (w e : ℕ) : Bool := !(Nat.beq (Nat.land (Nat.shiftRight w e) 1) 0)

theorem tb_eq (w e : ℕ) : tb w e = w.testBit e := by
  have h : Nat.land (Nat.shiftRight w e) 1 = 1 &&& (w >>> e) := Nat.and_comm _ _
  unfold tb Nat.testBit
  rw [h]
  generalize (1 &&& w >>> e) = X
  cases X <;> rfl

def rect (x J : ℕ) : ℕ → ℕ
  | 0 => 0
  | e + 1 => Nat.lor (cond (tb x e) (Nat.shiftLeft J (Nat.mul 12 e)) 0) (rect x J e)

def rectW (x : ℕ) : ℕ := rect x (Nat.xor (Nat.shiftRight x 12) 4095) 12

theorem rect_tb (x J i : ℕ) (hJ : J.testBit i = true) : ∀ n e : ℕ, e < n → x.testBit e = true →
    (rect x J n).testBit (12 * e + i) = true := by
  intro n
  induction n with
  | zero => intro e he; omega
  | succ n ih =>
    intro e he hx
    show ((cond (tb x n) (J <<< (12 * n)) 0) ||| rect x J n).testBit (12 * e + i) = true
    rw [Nat.testBit_or]
    by_cases hen : e = n
    · subst hen
      rw [tb_eq, hx]
      simp [Nat.testBit_shiftLeft, hJ]
    · rw [ih e (by omega) hx]
      simp

theorem rectW_tb (x e i : ℕ) (he : e < 12) (hi : i < 12) (h1 : x.testBit e = true)
    (h2 : x.testBit (12 + i) = false) : (rectW x).testBit (12 * e + i) = true := by
  apply rect_tb _ _ _ _ 12 e he h1
  show ((x >>> 12) ^^^ 4095).testBit i = true
  rw [Nat.testBit_xor, Nat.testBit_shiftRight, h2, tb4095]
  simp [hi]

def full : ℕ := 22300745198530623141535718272648361505980415

theorem full_eq : full = 2 ^ 144 - 1 := by norm_num [full]

theorem tb_land (a b q : ℕ) : (Nat.land a b).testBit q = (a.testBit q && b.testBit q) :=
  Nat.testBit_and a b q

theorem tb_lor (a b q : ℕ) : (Nat.lor a b).testBit q = (a.testBit q || b.testBit q) :=
  Nat.testBit_or a b q

theorem tb_xor (a b q : ℕ) : (Nat.xor a b).testBit q = Bool.xor (a.testBit q) (b.testBit q) :=
  Nat.testBit_xor a b q

theorem full_tb (q : ℕ) : full.testBit q = decide (q < 144) := by
  rw [full_eq, Nat.testBit_two_pow_sub_one]

theorem land_sub (h a : ℕ) (H : ∀ q, h.testBit q = true → a.testBit q = true) :
    Nat.land h a = h := by
  apply Nat.eq_of_testBit_eq
  intro q
  rw [tb_land]
  cases hh : h.testBit q
  · rfl
  · rw [H q hh]; rfl

theorem land_disj (a h : ℕ) (H : ∀ q, a.testBit q = true → h.testBit q = true → False) :
    Nat.land a h = 0 := by
  apply Nat.eq_of_testBit_eq
  intro q
  rw [tb_land, Nat.zero_testBit]
  cases ha : a.testBit q
  · rfl
  · cases hh : h.testBit q
    · rfl
    · exact (H q ha hh).elim

def orS (x s : ℕ) : ℕ := Nat.lor x (Nat.shiftRight x s)

def orSL (x s : ℕ) : ℕ := Nat.lor x (Nat.shiftLeft x s)

theorem orS_tb (x s q : ℕ) : (orS x s).testBit q = (x.testBit q || x.testBit (s + q)) := by
  show (x ||| x >>> s).testBit q = _
  rw [Nat.testBit_or, Nat.testBit_shiftRight]

theorem orSL_tb (x s q : ℕ) :
    (orSL x s).testBit q = (x.testBit q || (decide (s ≤ q) && x.testBit (q - s))) := by
  show (x ||| x <<< s).testBit q = _
  simp only [Nat.testBit_or, Nat.testBit_shiftLeft, ge_iff_le]

theorem orS_ex (k p x n s : ℕ)
    (hx : ∀ q, x.testBit q = true → ∃ j, j < n ∧ p.testBit (k * j + q) = true) (q : ℕ)
    (h : (orS x (k * s)).testBit q = true) : ∃ j, j < n + s ∧ p.testBit (k * j + q) = true := by
  rw [orS_tb, Bool.or_eq_true] at h
  rcases h with h | h
  · obtain ⟨j, hj, hp⟩ := hx q h
    exact ⟨j, by omega, hp⟩
  · obtain ⟨j, hj, hp⟩ := hx _ h
    refine ⟨j + s, by omega, ?_⟩
    rw [Nat.mul_add, Nat.add_assoc]; exact hp

theorem orSL_ex (k p x n s : ℕ)
    (hx : ∀ q, x.testBit q = true → ∃ j, j < n ∧ k * j ≤ q ∧ p.testBit (q - k * j) = true)
    (q : ℕ) (h : (orSL x (k * s)).testBit q = true) :
    ∃ j, j < n + s ∧ k * j ≤ q ∧ p.testBit (q - k * j) = true := by
  rw [orSL_tb, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with h | ⟨hs, h⟩
  · obtain ⟨j, hj, hq, hp⟩ := hx q h
    exact ⟨j, by omega, hq, hp⟩
  · obtain ⟨j, hj, hq, hp⟩ := hx _ h
    have e : q - k * (j + s) = q - k * s - k * j := by rw [Nat.mul_add]; omega
    refine ⟨j + s, by omega, ?_, ?_⟩
    · rw [Nat.mul_add]; omega
    · rw [e]; exact hp

def rowM : ℕ := 5445847423328601499764522166702896582657

theorem rowM_tb (q : ℕ) (h : rowM.testBit q = true) : q < 144 ∧ q % 12 = 0 := by
  have hlt : q < 144 := by
    by_contra hq
    have h0 : rowM.testBit q = false := by
      apply Nat.testBit_lt_two_pow
      have h1 : rowM < 2 ^ 144 := by norm_num [rowM]
      have h2 : (2 : ℕ) ^ 144 ≤ 2 ^ q := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    rw [h0] at h
    exact Bool.noConfusion h
  have hall : ∀ q : ℕ, q < 144 → rowM.testBit q = true → q % 12 = 0 := by decide +kernel
  exact ⟨hlt, hall q hlt h⟩

def rowsOf (p : ℕ) : ℕ := Nat.land (orS (orS (orS (orS p 6) 3) 1) 1) rowM

def colsOf (p : ℕ) : ℕ := Nat.land (orS (orS (orS (orS p 96) 48) 24) 12) 4095

def hullC (p : ℕ) : ℕ :=
  Nat.land (orSL (orSL (orSL (orSL (rowsOf p) 6) 3) 1) 1)
    (orSL (orSL (orSL (orSL (colsOf p) 96) 48) 24) 12)

def hull (p : ℕ) : ℕ := hullC (Nat.land p full)

theorem rowsOf_tb (p q : ℕ) (h : (rowsOf p).testBit q = true) :
    (q < 144 ∧ q % 12 = 0) ∧ ∃ j, j < 12 ∧ p.testBit (j + q) = true := by
  unfold rowsOf at h
  rw [tb_land, Bool.and_eq_true] at h
  refine ⟨rowM_tb q h.2, ?_⟩
  have h0 : ∀ q, p.testBit q = true → ∃ j, j < 1 ∧ p.testBit (1 * j + q) = true :=
    fun q hq => ⟨0, by norm_num, by simpa using hq⟩
  have h1 := orS_ex 1 p _ 1 6 h0
  have h2 := orS_ex 1 p _ _ 3 h1
  have h3 := orS_ex 1 p _ _ 1 h2
  have h4 := orS_ex 1 p _ _ 1 h3
  obtain ⟨j, hj, hp⟩ := h4 q h.1
  exact ⟨j, by omega, by simpa using hp⟩

theorem colsOf_tb (p q : ℕ) (h : (colsOf p).testBit q = true) :
    q < 12 ∧ ∃ j, j < 16 ∧ p.testBit (12 * j + q) = true := by
  unfold colsOf at h
  rw [tb_land, Bool.and_eq_true, tb4095, decide_eq_true_eq] at h
  refine ⟨h.2, ?_⟩
  have h0 : ∀ q, p.testBit q = true → ∃ j, j < 1 ∧ p.testBit (12 * j + q) = true :=
    fun q hq => ⟨0, by norm_num, by simpa using hq⟩
  have h1 := orS_ex 12 p _ 1 8 h0
  have h2 := orS_ex 12 p _ _ 4 h1
  have h3 := orS_ex 12 p _ _ 2 h2
  have h4 := orS_ex 12 p _ _ 1 h3
  obtain ⟨j, hj, hp⟩ := h4 q h.1
  exact ⟨j, by omega, hp⟩

theorem hullC_spec (p : ℕ) (hp : ∀ q, p.testBit q = true → q < 144) (q : ℕ)
    (h : (hullC p).testBit q = true) :
    q < 144 ∧ ∃ i e', i < 12 ∧ e' < 12 ∧ p.testBit (12 * (q / 12) + i) = true ∧
      p.testBit (12 * e' + q % 12) = true := by
  unfold hullC at h
  rw [tb_land, Bool.and_eq_true] at h
  obtain ⟨hR, hC⟩ := h
  have r0 : ∀ q, (rowsOf p).testBit q = true →
      ∃ j, j < 1 ∧ 1 * j ≤ q ∧ (rowsOf p).testBit (q - 1 * j) = true :=
    fun q hq => ⟨0, by norm_num, by omega, by simpa using hq⟩
  have r1 := orSL_ex 1 (rowsOf p) _ 1 6 r0
  have r2 := orSL_ex 1 (rowsOf p) _ _ 3 r1
  have r3 := orSL_ex 1 (rowsOf p) _ _ 1 r2
  have r4 := orSL_ex 1 (rowsOf p) _ _ 1 r3
  obtain ⟨j, hj, hjq, hr⟩ := r4 q hR
  obtain ⟨⟨hb, hm⟩, i, hi, hpi⟩ := rowsOf_tb p _ hr
  have c0 : ∀ q, (colsOf p).testBit q = true →
      ∃ j, j < 1 ∧ 12 * j ≤ q ∧ (colsOf p).testBit (q - 12 * j) = true :=
    fun q hq => ⟨0, by norm_num, by omega, by simpa using hq⟩
  have c1 := orSL_ex 12 (colsOf p) _ 1 8 c0
  have c2 := orSL_ex 12 (colsOf p) _ _ 4 c1
  have c3 := orSL_ex 12 (colsOf p) _ _ 2 c2
  have c4 := orSL_ex 12 (colsOf p) _ _ 1 c3
  obtain ⟨j', hj', hjq', hc⟩ := c4 q hC
  obtain ⟨hlt, e', he', hpe⟩ := colsOf_tb p _ hc
  have e1 : i + (q - 1 * j) = 12 * (q / 12) + i := by omega
  have e2 : q - 12 * j' = q % 12 := by omega
  rw [e1] at hpi
  rw [e2] at hpe
  have hb' := hp _ hpe
  exact ⟨by omega, i, e', hi, by omega, hpi, hpe⟩

theorem hull_spec (p q : ℕ) (h : (hull p).testBit q = true) :
    q < 144 ∧ ∃ i e', i < 12 ∧ e' < 12 ∧ p.testBit (12 * (q / 12) + i) = true ∧
      p.testBit (12 * e' + q % 12) = true := by
  have hp : ∀ q, (Nat.land p full).testBit q = true → q < 144 := by
    intro q hq
    rw [tb_land, full_tb, Bool.and_eq_true, decide_eq_true_eq] at hq
    exact hq.2
  obtain ⟨h1, i, e', hi, he, ha, hb⟩ := hullC_spec _ hp q h
  rw [tb_land, Bool.and_eq_true] at ha hb
  exact ⟨h1, i, e', hi, he, ha.1, hb.1⟩

def tw : List ℕ → ℕ → ℕ → ℕ
  | [], _, t => t
  | a :: l, o, t => tw l (Nat.lor o a) (Nat.lor t (Nat.land o a))

def priv (t a : ℕ) : ℕ := hull (Nat.land a (Nat.xor t full))

def hullsOK (t : ℕ) : List ℕ → ℕ → Bool
  | [], _ => true
  | a :: l, acc => Nat.beq (Nat.land (priv t a) a) (priv t a) &&
      (Nat.beq (Nat.land acc (priv t a)) 0 && hullsOK t l (Nat.lor acc (priv t a)))

def avOK1 (as : List ℕ) : Bool := hullsOK (tw as 0 0) as 0

def orL : List ℕ → ℕ
  | [] => 0
  | a :: l => Nat.lor a (orL l)

def rectOK1 (l : List ℕ) : Bool := avOK1 (l.map rectW)

def IsRect (R : ℕ → Prop) : Prop :=
  ∀ e i e' i' : ℕ, e < 12 → i < 12 → e' < 12 → i' < 12 →
    R (12 * e + i) → R (12 * e' + i') → R (12 * e + i')

def Part (zs : List ((ℕ → Prop) × ℕ)) : Prop :=
  (∀ z ∈ zs, IsRect z.1) ∧
  (∀ z ∈ zs, ∀ q, z.1 q → q < 144) ∧
  (zs.Pairwise (fun z z' => ∀ q, z.1 q → z'.1 q → False)) ∧
  (∀ q, q < 144 → ∃ z ∈ zs, z.1 q) ∧
  (∀ z ∈ zs, ∀ q, z.1 q → z.2.testBit q = true)

theorem Part.rect {zs : List ((ℕ → Prop) × ℕ)} (h : Part zs) :
    ∀ z ∈ zs, IsRect z.1 := h.1

theorem Part.bnd {zs : List ((ℕ → Prop) × ℕ)} (h : Part zs) :
    ∀ z ∈ zs, ∀ q, z.1 q → q < 144 := h.2.1

theorem Part.disj {zs : List ((ℕ → Prop) × ℕ)} (h : Part zs) :
    zs.Pairwise (fun z z' => ∀ q, z.1 q → z'.1 q → False) := h.2.2.1

theorem Part.cov {zs : List ((ℕ → Prop) × ℕ)} (h : Part zs) :
    ∀ q, q < 144 → ∃ z ∈ zs, z.1 q := h.2.2.2.1

theorem Part.sub {zs : List ((ℕ → Prop) × ℕ)} (h : Part zs) :
    ∀ z ∈ zs, ∀ q, z.1 q → z.2.testBit q = true := h.2.2.2.2

theorem pw_forall {α : Type} {R : α → α → Prop} (hs : ∀ a b, R a b → R b a) :
    ∀ l : List α, l.Pairwise R → ∀ a ∈ l, ∀ b ∈ l, a ≠ b → R a b := by
  intro l
  induction l with
  | nil => intro _ a ha; simp at ha
  | cons x l ih =>
    intro h a ha b hb hab
    rw [List.pairwise_cons] at h
    rcases List.mem_cons.mp ha with ha' | ha'
    · rcases List.mem_cons.mp hb with hb' | hb'
      · exact absurd (ha'.trans hb'.symm) hab
      · rw [ha']; exact h.1 b hb'
    · rcases List.mem_cons.mp hb with hb' | hb'
      · rw [hb']; exact hs _ _ (h.1 a ha')
      · exact ih h.2 a ha' b hb' hab

theorem tw_spec (q : ℕ) : ∀ (as : List ℕ) (o t : ℕ), (tw as o t).testBit q = false →
    t.testBit q = false ∧ (o.testBit q = true → ∀ a ∈ as, a.testBit q = false) ∧
    as.Pairwise (fun a b => ¬ (a.testBit q = true ∧ b.testBit q = true)) := by
  intro as
  induction as with
  | nil => intro o t h; exact ⟨h, fun _ a ha => by simp at ha, List.Pairwise.nil⟩
  | cons a l ih =>
    intro o t h
    obtain ⟨h1, h2, h3⟩ := ih (Nat.lor o a) (Nat.lor t (Nat.land o a)) h
    rw [tb_lor, Bool.or_eq_false_iff, tb_land] at h1
    refine ⟨h1.1, ?_, ?_⟩
    · intro ho b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · have h4 := h1.2
        rw [ho] at h4
        simpa using h4
      · exact h2 (by rw [tb_lor, ho]; rfl) b hb
    · refine List.pairwise_cons.mpr ⟨?_, h3⟩
      intro b hb hab
      have h4 := h2 (by rw [tb_lor, hab.1]; simp) b hb
      rw [h4] at hab
      exact Bool.noConfusion hab.2

theorem priv_in {zs : List ((ℕ → Prop) × ℕ)} (hP : Part zs) : ∀ z ∈ zs, ∀ q,
    (priv (tw (zs.map Prod.snd) 0 0) z.2).testBit q = true → z.1 q := by
  intro z hz q hq
  obtain ⟨hq144, i, e', hi, he', ha, hb⟩ := hull_spec _ q hq
  have key : ∀ x, x < 144 →
      (Nat.land z.2 (Nat.xor (tw (zs.map Prod.snd) 0 0) full)).testBit x = true → z.1 x := by
    intro x hx hbit
    rw [tb_land, tb_xor, full_tb, Bool.and_eq_true] at hbit
    obtain ⟨hzx, ht⟩ := hbit
    have ht' : (tw (zs.map Prod.snd) 0 0).testBit x = false := by simpa [hx] using ht
    obtain ⟨_, _, hpw⟩ := tw_spec x _ 0 0 ht'
    rw [List.pairwise_map] at hpw
    obtain ⟨z', hz', hzq⟩ := hP.cov x hx
    by_cases hzz : z' = z
    · rw [← hzz]; exact hzq
    · exfalso
      exact pw_forall (fun a b h h' => h ⟨h'.2, h'.1⟩) zs hpw z' hz' z hz hzz
        ⟨hP.sub z' hz' x hzq, hzx⟩
  have h1 := key _ (by omega) ha
  have h2 := key _ (by omega) hb
  have h3 := hP.rect z hz (q / 12) i e' (q % 12) (by omega) hi he' (Nat.mod_lt _ (by norm_num))
    h1 h2
  rwa [Nat.div_add_mod] at h3

theorem hullsOK_sound (t : ℕ) : ∀ (zs : List ((ℕ → Prop) × ℕ)) (acc : ℕ),
    (∀ z ∈ zs, ∀ q, (priv t z.2).testBit q = true → z.1 q) →
    (∀ z ∈ zs, ∀ q, z.1 q → z.2.testBit q = true) →
    zs.Pairwise (fun z z' => ∀ q, z.1 q → z'.1 q → False) →
    (∀ q, acc.testBit q = true → ∀ z ∈ zs, ¬ z.1 q) →
    hullsOK t (zs.map Prod.snd) acc = true := by
  intro zs
  induction zs with
  | nil => intros; rfl
  | cons z zs ih =>
    intro acc hh hs hd ha
    rw [List.pairwise_cons] at hd
    have hz := hh z List.mem_cons_self
    have e1 := land_sub _ _ (fun q hq => hs z List.mem_cons_self q (hz q hq))
    have e2 := land_disj acc (priv t z.2) (fun q h1 h2 => ha q h1 z List.mem_cons_self (hz q h2))
    have e3 := ih (Nat.lor acc (priv t z.2)) (fun z' hz' => hh z' (List.mem_cons_of_mem _ hz'))
      (fun z' hz' => hs z' (List.mem_cons_of_mem _ hz')) hd.2 (fun q hq z' hz' hz'q => by
        rw [tb_lor, Bool.or_eq_true] at hq
        rcases hq with hq | hq
        · exact ha q hq z' (List.mem_cons_of_mem _ hz') hz'q
        · exact hd.1 z' hz' q (hz q hq) hz'q)
    show (Nat.beq (Nat.land (priv t z.2) z.2) (priv t z.2) &&
      (Nat.beq (Nat.land acc (priv t z.2)) 0 &&
        hullsOK t (zs.map Prod.snd) (Nat.lor acc (priv t z.2)))) = true
    rw [e1, e2, e3, Nat.beq_refl]
    rfl

theorem avOK1_sound {zs : List ((ℕ → Prop) × ℕ)} (hP : Part zs) :
    avOK1 (zs.map Prod.snd) = true :=
  hullsOK_sound _ zs 0 (priv_in hP) hP.sub hP.disj (fun q hq => by simp at hq)

end PackedRect

def witnessWord (w : (Nat × Nat × Nat)) : Nat := w.1

def essentialB (mask target : Nat) (stock : List Nat) (entry : (Nat × Nat × Nat)) : Bool :=
  let (w,p,n) := entry
  mask.testBit p && mask.testBit n && target.testBit p && !target.testBit n &&
    (w.testBit p != w.testBit n) &&
    stock.all (fun x => x == w || x.testBit p == x.testBit n)

theorem essentialRequired {stock : List Nat} {entry : (Nat × Nat × Nat)} {S : Finset Nat} {k t : Nat}
    (ok : essentialB mask target stock entry = true)
    (sub : ∀ w ∈ S, w ∈ stock) (live : LiveWord mask target k t S) :
    witnessWord entry ∈ S := by
  obtain ⟨w,p,n⟩ := entry
  simp only [essentialB, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨mp,mn⟩,tp⟩,tn⟩,unequal⟩,rest⟩ := ok
  by_contra no
  have all : ∀ x ∈ S, AgreesAt p n x := by
    intro x hx
    have h := List.all_eq_true.mp rest x (sub x hx)
    have hw : x ≠ w := fun e => no (by simpa [witnessWord, e] using hx)
    simpa [hw, AgreesAt] using h
  have agree := liveAgrees live (mp.trans mn.symm) all
  have falseBit : target.testBit n = false := by simpa using tn
  simp [AgreesAt, tp, falseBit] at agree

theorem essentialWordsIn {stock : List Nat} {witnesses : List (Nat × Nat × Nat)} {S : Finset Nat} {k t : Nat}
    (ok : witnesses.all (essentialB mask target stock) = true)
    (sub : ∀ w ∈ S, w ∈ stock) (live : LiveWord mask target k t S) :
    (witnesses.map witnessWord).toFinset ⊆ S := by
  intro w hw
  obtain ⟨entry, mem, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hw)
  exact essentialRequired (List.all_eq_true.mp ok entry mem) sub live

theorem essentialLower {stock : List Nat} {witnesses : List (Nat × Nat × Nat)} {minimum : Nat}
    (proper : properWord mask target)
    (masked : ∀ w ∈ stock, Masked mask w)
    (ok : witnesses.all (essentialB mask target stock) = true)
    (bound : minimum ≤ (witnesses.map witnessWord).toFinset.card - 1) :
    Lower mask stock target minimum := by
  intro values build hit
  obtain ⟨k,t,S,hk,live,sub⟩ := extractWordLive masked build hit proper
  have card := Finset.card_le_card (essentialWordsIn ok sub live)
  have size := (liveWordSize live).2
  omega

theorem essentialLift {stock cutStock : List Nat} {witnesses : List (Nat × Nat × Nat)} {minimum cut prior : Nat}
    (proper : properWord mask target)
    (masked : ∀ w ∈ stock, Masked mask w)
    (ok : witnesses.all (essentialB mask target stock) = true)
    (submask : mask &&& cut = cut)
    (cutProper : properWord cut (target &&& cut))
    (supplies : ∀ w ∈ stock, AvailableWord cut cutStock (w &&& cut))
    (known : Lower cut cutStock (target &&& cut) prior)
    (bound : minimum ≤ prior + (flatSet cut (witnesses.map witnessWord).toFinset).card) :
    Lower mask stock target minimum := by
  intro values build hit
  obtain ⟨k,t,S,hk,live,sub⟩ := extractWordLive masked build hit proper
  have subW := essentialWordsIn ok sub live
  have subFlat : flatSet cut (witnesses.map witnessWord).toFinset ⊆ flatSet cut S :=
    Finset.filter_subset_filter _ subW
  have card := Finset.card_le_card subFlat
  have pf : ¬maskedFlat cut target := by simpa [maskedFlat, properWord] using cutProper
  obtain ⟨n, budget, built⟩ := maskedBuild live cut submask pf
  have starts : ∀ w ∈ projectedStock cut S, AvailableWord cut cutStock w := by
    intro w hw
    simp only [projectedStock, visibleWords, Finset.mem_insert, Finset.mem_image] at hw
    rcases hw with rfl | rfl | ⟨x,hx,rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact supplies _ (sub _ hx)
  obtain ⟨ys,len,built',out⟩ := buildableWords built starts
  have lower := known ys built' out
  omega

def unpackWitnesses (stock : List Nat) (codes : List Nat) : List (Nat × Nat × Nat) :=
  List.rec [] (fun code _ rest =>
    (stock.getD (code >>> 18) 0, (code >>> 9) &&& 511, code &&& 511) :: rest) codes

def DagAuto (mask goal : Nat) (select : Fin rows → Fin rows) : Prop :=
  Function.Surjective select ∧ relabel select mask = mask ∧ relabel select goal = goal

def mixStep (m : (List (Nat × Nat) × List (Nat × Nat))) (w : Nat) : Nat :=
  let left := List.rec 0 (fun (part,n) _ acc => ((w &&& part) <<< n) ||| acc) m.1
  let right := List.rec 0 (fun (part,n) _ acc => ((w &&& part) >>> n) ||| acc) m.2
  left ||| right

def BitLinear (f : Nat → Nat) : Prop :=
  ∀ w i, (f w).testBit i = true ↔ ∃ j, w.testBit j = true ∧ (f (2 ^ j)).testBit i = true

theorem bitLinearZero : BitLinear (fun _ => 0) := by
  simp [BitLinear]

theorem bitLinearOr {f g : Nat → Nat} (hf : BitLinear f) (hg : BitLinear g) :
    BitLinear (fun w => f w ||| g w) := by
  intro w i
  change ((f w ||| g w).testBit i = true) ↔ _
  simp only [Nat.testBit_or, Bool.or_eq_true]
  rw [hf w i, hg w i]
  constructor
  · rintro (⟨j,hw,hj⟩ | ⟨j,hw,hj⟩)
    · exact ⟨j,hw,Or.inl hj⟩
    · exact ⟨j,hw,Or.inr hj⟩
  · rintro ⟨j,hw,hj | hj⟩
    · exact Or.inl ⟨j,hw,hj⟩
    · exact Or.inr ⟨j,hw,hj⟩

theorem bitLinearLeft (mask n : Nat) : BitLinear (fun w => (w &&& mask) <<< n) := by
  intro w i
  simp only [Nat.testBit_shiftLeft, Nat.testBit_and, Nat.testBit_two_pow,
    Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨h, hw, hm⟩
    exact ⟨i-n,hw,h,rfl,hm⟩
  · rintro ⟨j,hw,h,rfl,hm⟩
    exact ⟨h,hw,hm⟩

theorem bitLinearRight (mask n : Nat) : BitLinear (fun w => (w &&& mask) >>> n) := by
  intro w i
  simp only [Nat.testBit_shiftRight, Nat.testBit_and, Nat.testBit_two_pow,
    Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hw,hm⟩
    exact ⟨n+i,hw,rfl,hm⟩
  · rintro ⟨j,hw,rfl,hm⟩
    exact ⟨hw,hm⟩

theorem mixStepLinear (move : (List (Nat × Nat) × List (Nat × Nat))) : BitLinear (mixStep move) := by
  obtain ⟨left, right⟩ := move
  unfold mixStep
  apply bitLinearOr
  · induction left with
    | nil => exact bitLinearZero
    | cons entry rest ih =>
      obtain ⟨part, count⟩ := entry
      exact bitLinearOr (bitLinearLeft part count) ih
  · induction right with
    | nil => exact bitLinearZero
    | cons entry rest ih =>
      obtain ⟨part, count⟩ := entry
      exact bitLinearOr (bitLinearRight part count) ih

def mixMove (move : (List (List (Nat × Nat) × List (Nat × Nat)))) (w : Nat) : Nat :=
  (List.rec (motive := fun _ => Nat → Nat) id
    (fun step _ next w => next (mixStep step w)) move) w

theorem bitLinearId : BitLinear id := by
  intro w i
  change w.testBit i = true ↔ ∃ j, w.testBit j = true ∧ (2 ^ j).testBit i = true
  simp [Nat.testBit_two_pow]

theorem bitLinearComp {f g : Nat → Nat} (hf : BitLinear f) (hg : BitLinear g) :
    BitLinear (fun w => f (g w)) := by
  intro w i
  change (f (g w)).testBit i = true ↔ ∃ j, w.testBit j = true ∧ (f (g (2 ^ j))).testBit i = true
  rw [hf]
  constructor
  · rintro ⟨j,gj,fj⟩
    obtain ⟨k,wk,gk⟩ := (hg w j).mp gj
    exact ⟨k,wk,(hf (g (2^k)) i).mpr ⟨j,gk,fj⟩⟩
  · rintro ⟨j,wj,h⟩
    obtain ⟨k,gk,fk⟩ := (hf (g (2^j)) i).mp h
    exact ⟨k,(hg w k).mpr ⟨j,wj,gk⟩,fk⟩

theorem mixMoveLinear (move : (List (List (Nat × Nat) × List (Nat × Nat)))) : BitLinear (mixMove move) := by
  induction move with
  | nil => exact bitLinearId
  | cons op ops ih =>
    change BitLinear (fun w => mixMove ops (mixStep op w))
    exact bitLinearComp ih (mixStepLinear op)

def permuteAxes (axes : List Nat) (offset row : Nat) : Nat :=
  offset ^^^ (List.rec (motive := fun _ => Nat → Nat) (fun _ => 0)
    (fun j _ next i => (if row.testBit i then 1 <<< j else 0) ||| next (i + 1)) axes) 0

theorem relabelLinear (select : Fin rows → Fin rows) : BitLinear (relabel select) := by
  intro w i
  by_cases inside : i < rows
  · let ii : Fin rows := ⟨i,inside⟩
    change (relabel select w).testBit ii.val = true ↔ _
    rw [relabelBit]
    constructor
    · intro h
      refine ⟨(select ii).val,h,?_⟩
      change (relabel select (2 ^ (select ii).val)).testBit ii.val = true
      rw [relabelBit, Nat.testBit_two_pow]
      simp
    · rintro ⟨j,h,bit⟩
      change (relabel select (2^j)).testBit ii.val = true at bit
      rw [relabelBit, Nat.testBit_two_pow, decide_eq_true_eq] at bit
      exact bit ▸ h
  · rw [relabelOutside _ _ _ (Nat.le_of_not_gt inside)]
    simp [relabelOutside _ _ _ (Nat.le_of_not_gt inside)]

theorem wordMoveAgreement {select : Fin rows → Fin rows} {mask : Nat} {move : (List (List (Nat × Nat) × List (Nat × Nat)))}
    (bounded : Masked (fullMask rows) mask)
    (basis : ∀ i : Fin rows, mask.testBit i.val = true →
      mixMove move (2 ^ i.val) = relabel select (2 ^ i.val))
    {w : Nat} (masked : Masked mask w) : mixMove move w = relabel select w := by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  rw [mixMoveLinear, relabelLinear]
  have source {j : Nat} (bit : w.testBit j = true) :
      mixMove move (2^j) = relabel select (2^j) := by
    have m : mask.testBit j = true := by
      have eq := congrArg (fun x : Nat => x.testBit j) masked
      simpa [Nat.testBit_and, bit] using eq
    have within : j < rows := by
      have eq := congrArg (fun x : Nat => x.testBit j) bounded
      simpa [Nat.testBit_and, fullMask, Nat.testBit_two_pow_sub_one, m] using eq
    exact basis ⟨j,within⟩ m
  constructor <;> rintro ⟨j,hj,hi⟩
  · exact ⟨j,hj,by rwa [← source hj]⟩
  · exact ⟨j,hj,by rwa [source hj]⟩

theorem relabelBasis {select inverse : Fin rows → Fin rows}
    (left : ∀ i, inverse (select i) = i) :
    ∀ j : Fin rows, select (inverse j) = j →
      relabel select (2 ^ j.val) = 2 ^ (inverse j).val := by
  intro j right
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases inside : i < rows
  · let pos : Fin rows := ⟨i,inside⟩
    change (relabel select (2 ^ j.val)).testBit pos.val = _
    rw [relabelBit, Nat.testBit_two_pow, Nat.testBit_two_pow]
    apply (Bool.eq_iff_iff).mpr
    simp only [decide_eq_true_eq]
    constructor
    · intro eq
      have e : j = select pos := Fin.ext eq
      rw [e,left]
    · intro eq
      have hp : inverse j = pos := Fin.ext eq
      rw [← hp, right]
  · rw [relabelOutside _ _ _ (Nat.le_of_not_gt inside), Nat.testBit_two_pow]
    have ne : (inverse j).val ≠ i := by have := (inverse j).isLt; omega
    simp [ne]

theorem dagAutoFromMove {select inverse : Fin rows → Fin rows} {mask goal : Nat} {move : (List (List (Nat × Nat) × List (Nat × Nat)))}
    (left : ∀ i, inverse (select i) = i)
    (right : ∀ i, select (inverse i) = i)
    (bm : Masked (fullMask rows) mask)
    (gm : Masked mask goal)
    (basis : ∀ i : Fin rows, mask.testBit i.val = true →
      mixMove move (2 ^ i.val) = 2 ^ (inverse i).val)
    (sameMask : mixMove move mask = mask) (sameGoal : mixMove move goal = goal) :
    DagAuto mask goal select ∧ ∀ w, Masked mask w → mixMove move w = relabel select w := by
  have agree {w : Nat} (hw : Masked mask w) : mixMove move w = relabel select w :=
    wordMoveAgreement bm (fun i h => (basis i h).trans (relabelBasis left i (right i)).symm) hw
  exact ⟨⟨fun i => ⟨inverse i,right i⟩,(agree (by simp [Masked])).symm.trans sameMask,
    (agree gm).symm.trans sameGoal⟩,fun _ h => agree h⟩

theorem maskedBelow {mask w : Nat} (bm : Masked (fullMask rows) mask)
    (bw : Masked mask w) : Masked (fullMask rows) w := by
  unfold Masked at *
  rw [← bw, Nat.land_assoc, bm, bw]

theorem maskedTransfer {mask w : Nat} {select : Fin rows → Fin rows}
    (same : relabel select mask = mask) (hw : Masked mask w) :
    Masked mask (relabel select w) := by
  unfold Masked at *
  rw [← same, ← relabelAnd, hw]

theorem liveMaskedImage {mask goal : Nat} {select : Fin rows → Fin rows}
    (auto : DagAuto mask goal select) (maskBounds : Masked (fullMask rows) mask)
    {k t : Nat} {S : Finset Nat} (live : LiveWord mask goal k t S)
    (masked : ∀ w ∈ S, Masked mask w) :
    LiveWord mask goal k t (S.image (relabel select)) := by
  let f := relabel select
  have hmask : f mask = mask := auto.2.1
  have inj {a b : Nat} (ma : Masked mask a) (mb : Masked mask b) :
      f a = f b → a = b :=
    relabelInj select auto.1 (maskedBelow maskBounds ma) (maskedBelow maskBounds mb)
  have proper {a : Nat} (ma : Masked mask a) (ha : properWord mask a) :
      properWord mask (f a) := by
    exact ⟨fun eq => ha.1 (inj ma (by simp [Masked]) (eq.trans (relabelZero select).symm)),
      fun eq => ha.2 (inj ma (by simp [Masked]) (eq.trans hmask.symm))⟩
  have freshImage {S : Finset Nat} {v : Nat} (hv : v ∉ S) (mv : Masked mask v)
      (ms : ∀ w ∈ S, Masked mask w) : f v ∉ S.image f := by
    intro hw
    obtain ⟨w,hs,eq⟩ := Finset.mem_image.mp hw
    exact hv (inj (ms w hs) mv eq ▸ hs)
  induction live using LiveWord.ind with
  | stop hp =>
    rw [Finset.image_singleton, auto.2.2]
    exact LiveWord.stop hp
  | @unary k t U a ha fresh tail ih =>
    let v := mask ^^^ a
    have ma := masked a (Finset.mem_insert_self ..)
    have mv : Masked mask v := by
      apply maskedGate (bank := [a]) (by simpa using ma)
      exact Or.inl ⟨a, Or.inr (Or.inr (by simp)), rfl⟩
    have hnew : ∀ w ∈ insert v U, Masked mask w := by
      intro w h
      rcases Finset.mem_insert.mp h with rfl | hU
      · exact mv
      · exact masked _ (Finset.mem_insert_of_mem hU)
    have fve : f v = mask ^^^ f a := by
      change relabel select (mask ^^^ a) = _
      rw [relabelXor, auto.2.1]
    have ht := ih hnew
    have hf := freshImage fresh mv masked
    change LiveWord mask goal (k+1) (t+1) ((insert a U).image f)
    rw [Finset.image_insert] at ht hf
    change LiveWord mask goal k t (insert (f v) (U.image f)) at ht
    rw [fve] at ht hf
    rw [Finset.image_insert]
    exact LiveWord.unary (proper ma ha) hf ht
  | @binary k t U a b op pa pb ab fresh tail ih =>
    let v := binWord op a b
    have ma := masked a (Finset.mem_insert_self ..)
    have mb := masked b (Finset.mem_insert_of_mem (Finset.mem_insert_self ..))
    have mv : Masked mask v := by
      apply maskedGate (bank := [a,b]) (by simpa using And.intro ma mb)
      exact Or.inr ⟨a,b,Or.inr (Or.inr (by simp)),Or.inr (Or.inr (by simp)),by
        cases op <;> simp [v, binWord]⟩
    have hnew : ∀ w ∈ insert v U, Masked mask w := by
      intro w h
      rcases Finset.mem_insert.mp h with rfl | hU
      · exact mv
      · exact masked _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hU))
    have fve : f v = binWord op (f a) (f b) := by
      cases op
      · exact relabelAnd ..
      · exact relabelOr ..
    have ht := ih hnew
    have hf := freshImage fresh mv masked
    change LiveWord mask goal (k+1) t ((insert a (insert b U)).image f)
    rw [Finset.image_insert] at ht
    change LiveWord mask goal k t (insert (f v) (U.image f)) at ht
    rw [fve] at ht
    rw [Finset.image_insert, Finset.image_insert, fve] at hf
    rw [Finset.image_insert, Finset.image_insert]
    exact LiveWord.binary (proper ma pa) (proper mb pb) (fun h => ab (inj ma mb h)) hf ht

def dagMoveWords (m : (List (List (Nat × Nat) × List (Nat × Nat)))) (ws : List Nat) : List Nat :=
  List.rec [] (fun w _ next => insertWord (mixMove m w) next) ws

theorem dagMoveSet {m : (List (List (Nat × Nat) × List (Nat × Nat)))} {ws : List Nat} {select : Fin rows → Fin rows}
    (agree : ∀ w ∈ ws, mixMove m w = relabel select w) :
    (dagMoveWords m ws).toFinset = ws.toFinset.image (relabel select) := by
  induction ws with
  | nil => simp [dagMoveWords]
  | cons w ws ih =>
    change (insertWord (mixMove m w) (dagMoveWords m ws)).toFinset = _
    rw [insertWordSet, ih (fun w hw => agree _ (List.mem_cons_of_mem _ hw)),
      agree _ List.mem_cons_self, List.toFinset_cons, Finset.image_insert]

def chartRow (chart : ({ rows : List Nat // rows.length = 24 })) (i : Nat) : Nat :=
  chart.val.getD i 0

def chartBits (w : Nat) (rows : List Nat) : Nat :=
  List.rec 0 (fun r _ packed => ((w >>> r) &&& 1) ||| (packed <<< 1)) rows

theorem chartBitsBit (w : Nat) (rows : List Nat) (i : Nat) (hi : i < rows.length) :
    (chartBits w rows).testBit i = w.testBit (rows.getD i 0) := by
  induction rows generalizing i with
  | nil => simp at hi
  | cons row rows ih =>
    change (((w >>> row) &&& 1) ||| (chartBits w rows <<< 1)).testBit i = _
    rw [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_shiftLeft]
    cases i with
    | zero => simp
    | succ i =>
      have lt : i < rows.length := by simpa using hi
      simp [ih i lt, Nat.testBit_succ]

def chartWord (chart : ({ rows : List Nat // rows.length = 24 })) (w : Nat) : Nat := chartBits w chart.val

def ChartOK (goal : Nat) (chart : ({ rows : List Nat // rows.length = 24 })) : Prop :=
  (∀ i : Fin 12, goal.testBit (chartRow chart i.val) = true) ∧
  (∀ i : Fin 12, goal.testBit (chartRow chart (12+i.val)) = false)

def chartCheck (goal : Nat) (chart : Option ({ rows : List Nat // rows.length = 24 })) : Bool :=
  chart.all fun c => @decide (ChartOK goal c) (by unfold ChartOK; infer_instance)

theorem chartOfCheck {goal : Nat} {chart : Option ({ rows : List Nat // rows.length = 24 })}
    (ok : chartCheck goal chart = true) (c : ({ rows : List Nat // rows.length = 24 })) (eq : chart = some c) :
    ChartOK goal c := by
  subst chart
  unfold ChartOK
  exact of_decide_eq_true ok

theorem chartWordBit (chart : ({ rows : List Nat // rows.length = 24 })) (w : Nat) {i : Nat} (hi : i < 24) :
    (chartWord chart w).testBit i = w.testBit (chartRow chart i) := by
  exact chartBitsBit w chart.val i (by rw [chart.property]; exact hi)

theorem chartPos {goal : Nat} {chart : ({ rows : List Nat // rows.length = 24 })} (ok : ChartOK goal chart) {i : Nat} (hi : i < 12) :
    goal.testBit (chartRow chart i) = true := ok.1 ⟨i,hi⟩

theorem chartNeg {goal : Nat} {chart : ({ rows : List Nat // rows.length = 24 })} (ok : ChartOK goal chart) {i : Nat} (hi : i < 12) :
    goal.testBit (chartRow chart (12+i)) = false := ok.2 ⟨i,hi⟩

theorem chartRectangles {goal : Nat} {chart : ({ rows : List Nat // rows.length = 24 })} {ws : List Nat}
    (ok : ChartOK goal chart) (nd : ws.Nodup) (kw : KWPartition goal ws.toFinset) :
    PackedRect.rectOK1 (ws.map (chartWord chart)) = true := by
  obtain ⟨f, good, rectangle⟩ := kw
  let label := fun p n => f (chartRow chart p) (chartRow chart (12+n))
  let part := fun w => ((fun q : Nat => q < 144 ∧ label (q/12) (q % 12) = w),
    PackedRect.rectW (chartWord chart w))
  have partition : PackedRect.Part (ws.map part) := by
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro z hz
      obtain ⟨w,_,rfl⟩ := List.mem_map.mp hz
      intro p n p' n' hp hn hp' hn' h h'
      have divmod (a b : Nat) (lt : b < 12) :
          (12*a+b)/12 = a ∧ (12*a+b)%12 = b := by omega
      have h1 := h.2
      have h2 := h'.2
      rw [(divmod p n hn).1, (divmod p n hn).2] at h1
      rw [(divmod p' n' hn').1, (divmod p' n' hn').2] at h2
      refine ⟨by omega,?_⟩
      rw [(divmod p n' hn').1, (divmod p n' hn').2]
      exact (rectangle _ _ _ _ (chartPos ok hp) (chartPos ok hp') (chartNeg ok hn)
        (chartNeg ok hn') (h1.trans h2.symm)).trans h1
    · intro z hz q hq
      obtain ⟨w,_,rfl⟩ := List.mem_map.mp hz
      exact hq.1
    · rw [List.pairwise_map]
      exact List.Pairwise.imp (fun hne q h1 h2 => hne (h1.2.symm.trans h2.2)) nd
    · intro q hq
      have member := (good _ _ (chartPos ok (show q/12 < 12 by omega))
        (chartNeg ok (Nat.mod_lt q (by decide : 0 < 12)))).1
      exact ⟨_, List.mem_map.mpr ⟨_,List.mem_toFinset.mp member,rfl⟩,hq,rfl⟩
    · intro z hz q hq
      obtain ⟨w,_,rfl⟩ := List.mem_map.mp hz
      obtain ⟨bound, same⟩ := hq
      have hp : q/12 < 12 := by omega
      have hn : q % 12 < 12 := Nat.mod_lt _ (by decide)
      have h := (good _ _ (chartPos ok hp) (chartNeg ok hn)).2
      change (label (q/12) (q % 12)).testBit (chartRow chart (q/12)) = true ∧
        (label (q/12) (q % 12)).testBit (chartRow chart (12+q % 12)) = false at h
      rw [same] at h
      have bit := PackedRect.rectW_tb (chartWord chart w) (q/12) (q % 12) hp hn
        ((chartWordBit chart w (by omega)).trans h.1)
        ((chartWordBit chart w (by omega)).trans h.2)
      rwa [Nat.div_add_mod] at bit
  have hw := PackedRect.avOK1_sound partition
  simpa only [PackedRect.rectOK1, List.map_map, Function.comp_def, part] using hw

theorem tightChart {goal mask : Nat} {chart : ({ rows : List Nat // rows.length = 24 })} {ws : List Nat} {fuel : Nat}
    (ok : ChartOK goal chart) (tight : ws.length = fuel + 1)
    (viable : WordViable mask goal (fuel,ws,[])) : PackedRect.rectOK1 (ws.map (chartWord chart)) = true := by
  obtain ⟨nd,k,t,cap,live⟩ := viable
  change k ≤ fuel at cap
  have card := (liveWordSize live).2
  rw [List.toFinset_card_of_nodup nd] at card
  change (ws : List Nat).length + t ≤ k + 1 at card
  have ht : t = 0 := by omega
  have hk : ws.toFinset.card = k + 1 := by
    have q : ws.toFinset.card = ws.length := List.toFinset_card_of_nodup nd
    omega
  subst t
  exact chartRectangles ok nd (kwFromLive live hk)

def dagForceWord {α : Type} (word : Nat) (cont : Nat → α) : α :=
  Nat.rec (cont 0) (fun k _ => cont (k + 1)) word

theorem dagForceWordEq {α : Type} (word : Nat) (cont : Nat → α) :
    dagForceWord word cont = cont word := by cases word <;> rfl

def dagForceWords (words : List Nat) (cont : List Nat → Bool) : Bool :=
  (List.rec (motive := fun _ => (List Nat → Bool) → Bool) (fun k => k [])
    (fun w _ next k => dagForceWord w (fun v => next (fun rest => k (v :: rest)))) words) cont

theorem dagForceWordsEq (words : List Nat) (cont : List Nat → Bool) :
    dagForceWords words cont = cont words := by
  induction words generalizing cont with
  | nil => rfl
  | cons w ws ih =>
    change dagForceWord w (fun v => dagForceWords ws (fun rest => cont (v :: rest))) = _
    rw [dagForceWordEq, ih]

def dagBoundCloses (target : Nat) (state : (Nat × List Nat × List (Nat × Nat × Nat))) (bound : (Nat × List Nat × Nat × Nat)) : Bool :=
  let (mask, stock, lower, goal) := bound
  let (fuel, ws, history) := state
  (target &&& mask) == goal && goal != 0 && goal != mask &&
    dagForceWord (fuel - flatCount mask ws) (fun remaining =>
      if Nat.blt remaining lower then
        dagForceWords (recipeStart mask stock ws) (fun start =>
          if Nat.blt (start.length + remaining) lower then
            dagForceWords (recipeClosure mask stock history start) (fun needed =>
              if Nat.blt (needed.length + remaining) lower then
                dagForceWords (replayRecipes mask needed history.reverse stock) (fun replay =>
                  decide (replay.length + remaining < lower) &&
                    ws.all (fun w => availableB mask (replay ++ stock) (w &&& mask)))
              else false)
          else false)
      else false)

theorem dagBoundClosesEq (target : Nat) (state : (Nat × List Nat × List (Nat × Nat × Nat))) (bound : (Nat × List Nat × Nat × Nat)) :
    dagBoundCloses target state bound = boundCloses target state bound := by
  obtain ⟨fuel, ws, history⟩ := state
  obtain ⟨mask, stock, lower, goal⟩ := bound
  simp [dagBoundCloses, boundCloses, dagForceWordsEq, dagForceWordEq, Nat.blt_eq]

def dagKnownCloses (target : Nat) (bounds : List (Nat × List Nat × Nat × Nat)) (state : (Nat × List Nat × List (Nat × Nat × Nat))) : Bool :=
  List.rec false (fun bound _ later => dagBoundCloses target state bound || later) bounds

theorem dagKnownClosesEq (target : Nat) (bounds : List (Nat × List Nat × Nat × Nat)) (state : (Nat × List Nat × List (Nat × Nat × Nat))) :
    dagKnownCloses target bounds state = knownCloses target bounds state := by
  induction bounds with
  | nil => rfl
  | cons bound bounds ih =>
    change (dagBoundCloses target state bound || dagKnownCloses target bounds state) =
      (boundCloses target state bound || knownCloses target bounds state)
    rw [dagBoundClosesEq, ih]

def dagAllowedRoot (witnesses : List (Nat × Nat × Nat)) (ws : List Nat) : Bool :=
  witnesses.all (fun entry => ws.contains (witnessWord entry))

def dagTrace (mask : Nat) (stock : List Nat) (fuel : Nat) (forest : (Nat → Nat × Nat))
    (i : Nat) : Option (Nat × List Nat × List (Nat × Nat × Nat)) :=
  (Nat.rec (motive := fun _ => Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))) (fun _ => none)
    (fun _ previous j =>
      let (parent, token) := forest j
      if parent == 0 then
        if token < 2 ^ stock.length then some (rootState stock fuel token) else none
      else (previous (parent - 1)).bind (childState mask token)) (fuel + 1)) i

def dagRef (count : Nat) (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat)))
    (moves : Array (List (List (Nat × Nat) × List (Nat × Nat)))) (links : (Nat → Nat → Option (Nat × Nat))) (parent token : Nat) (state : (Nat × List Nat × List (Nat × Nat × Nat))) : Bool :=
  match links parent token with
  | none => false
  | some (destination, auto) =>
    Nat.blt destination count &&
      match states destination with
      | none => false
      | some saved =>
        saved.1 == state.1 &&
          if auto == 0 then saved.2.1 == state.2.1
          else match moves[auto-1]? with
               | none => false
               | some m => saved.2.1 == dagMoveWords m state.2.1

def dagPartition (directed : Bool) (ws : List Nat) : Nat → Nat → Bool :=
  List.rec
    (fun p n => Nat.beq p 0 || Nat.beq n 0)
    (fun w _ rest p n =>
      Nat.beq p 0 || Nat.beq n 0 ||
      dagForceWord (p &&& w) (fun up =>
        dagForceWord (n &&& w) (fun down =>
          rest up down &&
            dagForceWord (p ^^^ up) (fun offP =>
              dagForceWord (if directed then n else n ^^^ down) (rest offP))))) ws

theorem dagOffBits {v w : Nat} {i : Nat} (bit : (v ^^^ (v &&& w)).testBit i = true) :
    v.testBit i = true ∧ w.testBit i = false := by
  rw [Nat.testBit_xor, Nat.testBit_and] at bit
  cases hv : v.testBit i <;> cases hw : w.testBit i <;> simp [hv, hw] at bit ⊢

theorem dagPartitionSound {directed : Bool} {ws : List Nat} {positive negative : Nat}
    (fail : dagPartition directed ws positive negative = false) :
    ∃ p n, positive.testBit p = true ∧ negative.testBit n = true ∧
      ∀ w ∈ ws, if directed then w.testBit p = true → w.testBit n = true
                  else w.testBit p = w.testBit n := by
  have nonempty {w : Nat} (hn : w ≠ 0) : ∃ j, w.testBit j = true := by
    by_contra! all
    apply hn
    apply Nat.eq_of_testBit_eq
    intro i
    simp [all i]
  induction ws generalizing positive negative with
  | nil =>
    change (Nat.beq positive 0 || Nat.beq negative 0) = false at fail
    simp only [Bool.or_eq_false_iff] at fail
    obtain ⟨p,hp⟩ := nonempty (w := positive) (fun eq => by simp [eq] at fail)
    obtain ⟨n,hn⟩ := nonempty (w := negative) (fun eq => by simp [eq] at fail)
    exact ⟨p,n,hp,hn,by simp⟩
  | cons w ws ih =>
    change (Nat.beq positive 0 || Nat.beq negative 0 ||
      dagForceWord (positive &&& w) (fun up =>
        dagForceWord (negative &&& w) (fun down =>
          dagPartition directed ws up down &&
            dagForceWord (positive ^^^ up) (fun offP =>
              dagForceWord (if directed then negative else negative ^^^ down)
                (dagPartition directed ws offP))))) = false at fail
    simp only [dagForceWordEq, Bool.or_eq_false_iff, Bool.and_eq_false_iff] at fail
    rcases fail.2 with on | off
    · obtain ⟨p,n,hp,hn,agree⟩ := ih on
      rw [Nat.testBit_and, Bool.and_eq_true] at hp hn
      refine ⟨p,n,hp.1,hn.1,?_⟩
      intro a ha
      rcases List.mem_cons.mp ha with rfl | tail
      · simp [hp.2, hn.2]
      · exact agree _ tail
    · obtain ⟨p,n,hp,hn,agree⟩ := ih off
      have hp' := dagOffBits hp
      cases mode : directed
      · have hn' : negative.testBit n = true ∧ w.testBit n = false := by
          apply dagOffBits
          simpa [mode] using hn
        refine ⟨p,n,hp'.1,hn'.1,?_⟩
        intro a ha
        rcases List.mem_cons.mp ha with rfl | tail
        · simp [hp'.2, hn'.2]
        · simpa [mode] using agree _ tail
      · have hn' : negative.testBit n = true := by simpa [mode] using hn
        refine ⟨p,n,hp'.1,hn',?_⟩
        intro a ha
        rcases List.mem_cons.mp ha with rfl | tail
        · simp [hp'.2]
        · simpa [mode] using agree _ tail

theorem dagPartitionLive {mask goal : Nat} {ws : List Nat} {k t : Nat} {directed : Bool}
    (goalMask : Masked mask goal) (live : LiveWord mask goal k t ws.toFinset)
    (noNot : directed = true → t = 0) :
    dagPartition directed ws goal (mask ^^^ goal) = true := by
  by_contra fail
  have openPair : dagPartition directed ws goal (mask ^^^ goal) = false := by
    cases h : dagPartition directed ws goal (mask ^^^ goal) <;> simp_all
  obtain ⟨p,n,hp,hn,agree⟩ := dagPartitionSound openPair
  have pm := positiveInMask goalMask hp
  have nm : mask.testBit n = true ∧ goal.testBit n = false := by
    rw [Nat.testBit_xor] at hn
    have implied := fun ht : goal.testBit n = true => positiveInMask goalMask ht
    cases hm : mask.testBit n <;> cases ht : goal.testBit n <;> simp_all
  cases mode : directed with
  | false =>
    have same := liveAgrees live (pm.trans nm.1.symm) (fun w hw => by
      simpa [mode,AgreesAt] using agree w (List.mem_toFinset.mp hw))
    simp [AgreesAt, hp, nm.2] at same
  | true =>
    have ht := noNot mode
    subst t
    obtain ⟨w,hw,a,b⟩ := liveDirected live hp nm.2
    have same := agree w (List.mem_toFinset.mp hw)
    simp [mode, a, b] at same

def dagForceCache (tags : List (Nat × Nat)) (use : List (Nat × Nat) → Bool) : Bool :=
  (List.rec (motive := fun _ => (List (Nat × Nat) → Bool) → Bool) (fun k => k [])
    (fun tag _ next k =>
      dagForceWord tag.1 (fun up => dagForceWord tag.2 (fun down =>
        next (fun tail => k ((up,down)::tail))))) tags) use

theorem dagForceCacheEq (tags : List (Nat × Nat)) (use : List (Nat × Nat) → Bool) :
    dagForceCache tags use = use tags := by
  induction tags generalizing use with
  | nil => rfl
  | cons tag rest ih =>
    obtain ⟨a,b⟩ := tag
    change dagForceWord a (fun up => dagForceWord b (fun down =>
      dagForceCache rest (fun tail => use ((up,down)::tail)))) = _
    simp only [dagForceWordEq, ih]

def dagSignalContrast (directed : Bool) (full : Nat) (tag : (Nat × Nat)) : Nat :=
  if directed then tag.1 &&& (tag.2 ^^^ full) else tag.1 ^^^ tag.2

def dagCountStep (acc : (Nat × Nat × Nat)) (column : Nat) : (Nat × Nat × Nat) :=
  (acc.1 ||| column, acc.2.1 ||| (acc.1 &&& column), acc.2.2 ||| (acc.2.1 &&& column))

def dagCountSigns (directed : Bool) (full : Nat) (tags : List (Nat × Nat))
    (use : (Nat × Nat × Nat) → Bool) : Bool :=
  (List.rec (motive := fun _ => ((Nat × Nat × Nat) → Bool) → Bool) (fun k => k (0,0,0))
    (fun tag _ more k =>
      dagForceWord (dagSignalContrast directed full tag) (fun column =>
        more (fun acc =>
          dagForceWord (acc.1 ||| column) (fun once =>
            dagForceWord (acc.2.1 ||| (acc.1 &&& column)) (fun twice =>
              dagForceWord (acc.2.2 ||| (acc.2.1 &&& column)) (fun thrice => k (once,twice,thrice)))))))
    tags) use

theorem dagCountSignsEq (directed : Bool) (full : Nat) (tags : List (Nat × Nat))
    (use : (Nat × Nat × Nat) → Bool) : dagCountSigns directed full tags use =
    use (tags.foldr (fun tag acc => dagCountStep acc (dagSignalContrast directed full tag)) (0,0,0)) := by
  induction tags generalizing use with
  | nil => rfl
  | cons tag tags ih =>
    change dagForceWord (dagSignalContrast directed full tag) (fun column =>
      dagCountSigns directed full tags (fun acc =>
        dagForceWord (acc.1 ||| column) (fun once =>
          dagForceWord (acc.2.1 ||| (acc.1 &&& column)) (fun twice =>
            dagForceWord (acc.2.2 ||| (acc.2.1 &&& column)) (fun thrice => use (once,twice,thrice)))))) = _
    simp only [dagForceWordEq, ih]
    rfl

def dagHighest (value : Nat) : Nat :=
  (Nat.rec (motive := fun _ => Nat → Nat → Nat) (fun _ offset => offset)
    (fun i next w offset =>
      let shift := 1 <<< i
      dagForceWord (w >>> shift) (fun upper =>
        if Nat.beq upper 0 then next w offset else next upper (offset+shift))) 8) value 0

def dagSampleMiss (sample : (Nat × Nat)) (full : Nat) (normal tight : (Nat × Nat × Nat))
    (x y out : (Nat × Nat)) (directed : Bool) (op keep : Nat) : List Nat :=
  let counts := if directed then tight else normal
  let dx := if keep.testBit 0 then 0 else dagSignalContrast directed full x
  let dy := if op == 2 || keep.testBit 1 then 0 else dagSignalContrast directed full y
  let rest := counts.2.2 ||| (counts.2.1 ^^^ (counts.2.1 &&& dx &&& dy)) |||
    (counts.1 ^^^ (counts.1 &&& (dx ||| dy)))
  dagForceWord ((rest ||| dagSignalContrast directed full out) ^^^ full) (fun missing =>
    if Nat.beq missing 0 then [] else [unpack sample.1 18 (dagHighest missing)])

def dagPairReject (mask goal : Nat) (directed : Bool) (ws : List Nat) (pairs : List Nat) : Bool :=
  pairs.any fun code =>
    let p := code &&& 511
    let n := code >>> 9
    goal.testBit p && mask.testBit n && !goal.testBit n &&
      ws.all (fun w => if directed then !(w.testBit p) || w.testBit n
                       else w.testBit p == w.testBit n)

theorem dagPairsOpen {mask goal : Nat} {ws : List Nat} {pairs : List Nat} {k t : Nat} {directed : Bool}
    (masked : Masked mask goal) (live : LiveWord mask goal k t ws.toFinset)
    (noNot : directed = true → t = 0) : dagPairReject mask goal directed ws pairs = false := by
  apply Bool.eq_false_iff.mpr
  intro close
  obtain ⟨code,_,check⟩ := List.any_eq_true.mp close
  simp only [Bool.and_eq_true, Bool.not_eq_true, List.all_eq_true] at check
  obtain ⟨⟨⟨hp, mn⟩, hn⟩, bank⟩ := check
  have neg : goal.testBit (code >>> 9) = false := by simpa using hn
  cases mode : directed
  · have h := liveAgrees live ((positiveInMask masked hp).trans mn.symm) (fun w hw => by
      have pair := bank _ (List.mem_toFinset.mp hw)
      simpa [mode, AgreesAt] using pair)
    simp [AgreesAt, hp, neg] at h
  · have ht := noNot mode
    subst t
    obtain ⟨word,mem,on,off⟩ := liveDirected live hp neg
    have pair := bank _ (List.mem_toFinset.mp mem)
    simp [mode,on,off] at pair

def dagLocal (mask goal : Nat) (chart : Option ({ rows : List Nat // rows.length = 24 }))
    (cut : ((Nat × List Nat × List (Nat × Nat × Nat)) → Bool)) (state : (Nat × List Nat × List (Nat × Nat × Nat))) : Bool :=
  let (fuel,ws,_) := state
  ws.length > fuel + 1 ||
    (!ws.contains goal &&
      (fuel == 0 ||
        (if ws.length == fuel + 1 then
           chart.any (fun c => !PackedRect.rectOK1 (ws.map (chartWord c)))
         else false) ||
        cut state ||
        (if ws.length == fuel + 1 then !dagPartition true ws goal (mask ^^^ goal)
         else !dagPartition false ws goal (mask ^^^ goal))))

def dagSizeFloor (n op keep : Nat) : Nat :=
  (n - (if keep.testBit 0 then 0 else 1) -
    (if op == 2 || keep.testBit 1 then 0 else 1)) + 1

def dagTooWide (n fuel token : Nat) : Bool :=
  dagSizeFloor n (token / 4 % 3) (token % 4) > (fuel-1) + 1

def dagKept (ws : List Nat) (op keep x y : Nat) : List Nat :=
  keepWord (op == 2 || keep.testBit 1) y (keepWord (keep.testBit 0) x ws)

def dagGateWord (mask op x y : Nat) : Nat :=
  if Nat.beq op 0 then x &&& y else if Nat.beq op 1 then x ||| y else mask ^^^ x

def dagDirectChild (mask : Nat) (state : (Nat × List Nat × List (Nat × Nat × Nat))) (a b op keep x y out : Nat) : Option (Nat × List Nat × List (Nat × Nat × Nat)) :=
  let (fuel, ws, history) := state
  if fuel == 0 || b ≥ ws.length || (if op == 2 then a != b || keep ≥ 2 else a ≥ b) then none
  else if out == 0 || out == mask || ws.contains out then none
  else
    some (fuel-1, insertWord out (dagKept ws op keep x y), (out,x,y) :: history)

theorem dagDirectChildEq {mask a b op keep : Nat} {state : (Nat × List Nat × List (Nat × Nat × Nat))}
    (hb : b < 64) (hop : op < 3) (hk : keep < 4) :
    let x := state.2.1.getD a 0
    let y := state.2.1.getD b 0
    dagDirectChild mask state a b op keep x y (dagGateWord mask op x y) =
      childState mask (gateToken a b op keep) state := by
  obtain ⟨fuel,ws,history⟩ := state
  obtain ⟨keepEq,opEq,aEq,bEq⟩ := gateTokenFields (a := a) hb hop hk
  simp only [childState, keepEq, opEq, aEq, bEq]
  rfl

def dagTagBases (stock : List Nat) (positive negative width : Nat) : List (Nat × (Nat × Nat)) :=
  (List.rec (motive := fun _ => Nat → List (Nat × (Nat × Nat))) (fun _ => [])
    (fun w _ next i => (w, unpack positive width i, unpack negative width i) :: next (i+1)) stock) 0

def dagTagRoot (bank : List (Nat × (Nat × Nat))) (token : Nat) : List (Nat × (Nat × Nat)) :=
  (List.rec (motive := fun _ => Nat → List (Nat × (Nat × Nat))) (fun _ => [])
    (fun tag _ next k =>
      if Nat.beq (k &&& 1) 0 then next (k >>> 1) else tag :: next (k >>> 1)) bank) token

def dagTagKeep (keep : Bool) (w : Nat) (bank : List (Nat × (Nat × Nat))) : List (Nat × (Nat × Nat)) :=
  if keep then bank
  else List.rec [] (fun tag tail next => if Nat.beq tag.1 w then tail else tag :: next) bank

def dagTagInsert (tag : (Nat × (Nat × Nat))) (bank : List (Nat × (Nat × Nat))) : List (Nat × (Nat × Nat)) :=
  List.rec [tag] (fun old tail next => if Nat.ble tag.1 old.1 then tag :: old :: tail else old :: next) bank

def dagTagStep (mask full token : Nat) (bank : List (Nat × (Nat × Nat))) : List (Nat × (Nat × Nat)) :=
  let keep := token % 4
  let op := token / 4 % 3
  let x := bank.getD (token / (4*3*64)) (0,0,0)
  let y := bank.getD (token / (4*3) % 64) (0,0,0)
  let tag := (dagGateWord mask op x.1 y.1, dagGateWord full op x.2.1 y.2.1, dagGateWord full op x.2.2 y.2.2)
  dagTagInsert tag (dagTagKeep (op == 2 || keep.testBit 1) y.1 (dagTagKeep (keep.testBit 0) x.1 bank))

def dagTraceTags (mask width : Nat) (root : List (Nat × (Nat × Nat))) (fuel : Nat) (forest : (Nat → Nat × Nat))
    (i : Nat) : List (Nat × Nat) :=
  let tags := (Nat.rec (motive := fun _ => Nat → List (Nat × (Nat × Nat))) (fun _ => [])
    (fun _ previous j =>
      let (parent, token) := forest j
      if Nat.beq parent 0 then dagTagRoot root token
      else dagTagStep mask (fullMask width) token (previous (parent-1))) (fuel+1)) i
  List.rec [] (fun tag _ rest => tag.2 :: rest) tags

def dagPackWords (ws : List Nat) : Nat :=
  List.rec 0 (fun w _ tail => (w &&& fullMask 512) ||| (tail <<< 512)) ws

def dagLaneMarks (n : Nat) : Nat :=
  Nat.rec 0 (fun _ more => 1 ||| (more <<< 512)) n

def dagOmitted (a b : Nat) (left right : Bool) : Nat :=
  (if left then 0 else 1 <<< (512*a)) ||| (if right then 0 else 1 <<< (512*b))

def dagPackedPair (mask goal packed marks erased out : Nat) (directed : Bool) (pairs : List Nat) : Bool :=
  pairs.any fun code =>
    dagForceWord code (fun code =>
      dagForceWord (code &&& 511) (fun p =>
        dagForceWord (code >>> 9) (fun n =>
          let up := (packed >>> p) &&& marks
          let down := (packed >>> n) &&& marks
          let contrast := if directed then up &&& (down ^^^ marks) else up ^^^ down
          let gateOK := if directed then !out.testBit p || out.testBit n else out.testBit p == out.testBit n
          goal.testBit p && mask.testBit n && !goal.testBit n && Nat.blt p 512 && Nat.blt n 512 &&
            gateOK && Nat.beq (contrast &&& (marks ^^^ erased)) 0)))

theorem dagPackBits {ws : List Nat} {i row : Nat} (inside : i < ws.length) (width : row < 512) :
    (dagPackWords ws).testBit (512*i+row) = (ws.getD i 0).testBit row := by
  induction ws generalizing i with
  | nil => simp at inside
  | cons w ws ih =>
    change ((w &&& fullMask 512) ||| (dagPackWords ws <<< 512)).testBit (512*i+row) = _
    rw [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft]
    cases i with
    | zero => simp [fullMask, Nat.testBit_two_pow_sub_one, width, Nat.not_le.mpr width]
    | succ i =>
      have hi : i < ws.length := by simpa using inside
      have crossed : 512 ≤ 512*i.succ+row := by omega
      have offset : 512*i.succ+row-512 = 512*i+row := by omega
      have past : ¬ 512*i.succ+row < 512 := by omega
      simp [crossed, offset, fullMask, Nat.testBit_two_pow_sub_one, past, ih hi]

theorem dagMarkBits {length i : Nat} (inside : i < length) :
    (dagLaneMarks length).testBit (512*i) = true := by
  induction length generalizing i with
  | zero => omega
  | succ length ih =>
    change (1 ||| (dagLaneMarks length <<< 512)).testBit (512*i) = true
    rw [Nat.testBit_or, Nat.testBit_shiftLeft]
    cases i with
    | zero => simp
    | succ i =>
      have hi : i < length := by omega
      have crossed : 512 ≤ 512*i.succ := by omega
      have offset : 512*i.succ-512 = 512*i := by omega
      simp [crossed, offset, ih hi]

def dagCheckChildren (mask goal : Nat) (chart : Option ({ rows : List Nat // rows.length = 24 })) (cut : ((Nat × List Nat × List (Nat × Nat × Nat)) → Bool))
    (reference : Nat → (Nat × List Nat × List (Nat × Nat × Nat)) → Bool) (state : (Nat × List Nat × List (Nat × Nat × Nat))) (sample : (Nat × Nat)) (tags : List (Nat × Nat)) : Bool :=
  let n := state.2.1.length
  (n ≤ 64) && !state.2.1.contains goal &&
  dagForceWord (dagPackWords state.2.1) (fun packed =>
    dagForceWord (dagLaneMarks n) (fun marks =>
      dagForceCache tags (fun tags =>
    dagForceWord (fullMask sample.2) (fun full =>
      dagCountSigns false full tags (fun normal =>
        dagCountSigns true full tags (fun tight =>
          let visit := fun a b op retains =>
            dagForceWord (state.2.1.getD a 0) (fun x =>
              dagForceWord (state.2.1.getD b 0) (fun y =>
                dagForceWord (dagGateWord mask op x y) (fun out =>
                  let xs := tags.getD a (0,0)
                  let ys := tags.getD b (0,0)
                  dagForceWord (dagGateWord full op xs.1 ys.1) (fun up =>
                    dagForceWord (dagGateWord full op xs.2 ys.2) (fun down =>
                      treeBlock 0 retains (fun keep =>
                        let token := gateToken a b op keep
                        if dagTooWide n state.1 token then true else
                          let directed := dagSizeFloor n op keep == (state.1-1)+1
                          let pairs := dagSampleMiss sample full normal tight xs ys (up,down) directed op keep
                          let erased := dagOmitted a b (keep.testBit 0) (op == 2 || keep.testBit 1)
                          if dagPackedPair mask goal packed marks erased out directed pairs then true
                          else match dagDirectChild mask state a b op keep x y out with
                          | none => true
                          | some (fuel, ws, history) => dagForceWords ws (fun forced =>
                            let child := (fuel, forced, history)
                            reference token child || dagLocal mask goal chart cut child)))))))
          treeBlock 0 n (fun a =>
            visit a a 2 2 && treeBlock (a+1) (n-(a+1)) (fun b =>
              treeBlock 0 2 (fun op => visit a b op 4)))))))))

def dagStateOK (mask : Nat) (ws : List Nat) : Bool :=
  (ws.dedup.length == ws.length) && ws.all (fun w => w &&& mask == w)

theorem dagStateOKSpec {mask : Nat} {ws : List Nat} (ok : dagStateOK mask ws = true) :
    ws.Nodup ∧ ∀ w ∈ ws, Masked mask w := by
  simp only [dagStateOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at ok
  exact ⟨List.nodup_iff_length_dedup_eq.mpr ok.1, ok.2⟩

def dagCheckNode (mask goal : Nat) (chart : Option ({ rows : List Nat // rows.length = 24 })) (cut : ((Nat × List Nat × List (Nat × Nat × Nat)) → Bool))
    (count : Nat) (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))) (moves : Array (List (List (Nat × Nat) × List (Nat × Nat)))) (links : (Nat → Nat → Option (Nat × Nat)))
    (sample : (Nat × Nat)) (tags : Nat → List (Nat × Nat)) (i : Nat) : Bool :=
  match states i with
  | none => false
  | some (fuel, ws, history) => dagForceWords ws (fun forced =>
      dagStateOK mask forced && dagCheckChildren mask goal chart cut
        (dagRef count states moves links (i+1)) (fuel, forced, history) sample (tags i))

def dagCheckRoots (mask goal : Nat) (chart : Option ({ rows : List Nat // rows.length = 24 })) (cut : ((Nat × List Nat × List (Nat × Nat × Nat)) → Bool))
    (witnesses : List (Nat × Nat × Nat)) (reference : Nat → (Nat × List Nat × List (Nat × Nat × Nat)) → Bool) (stock : List Nat)
    (fuel : Nat) : Bool :=
  treeBlock 0 (2^stock.length) fun token =>
    let state := rootState stock fuel token
    !dagAllowedRoot witnesses state.2.1 || dagLocal mask goal chart cut state || reference token state

theorem dagLocalOpen {mask goal : Nat} {chart : Option ({ rows : List Nat // rows.length = 24 })}
    {cut : ((Nat × List Nat × List (Nat × Nat × Nat)) → Bool)} {state : (Nat × List Nat × List (Nat × Nat × Nat))}
    (masked : Masked mask goal) (chartOK : ∀ c, chart = some c → ChartOK goal c)
    (viable : WordViable mask goal state) (noCut : cut state = false) :
    dagLocal mask goal chart cut state = false := by
  obtain ⟨fuel,ws,history⟩ := state
  have ⟨nd,k,t,cap,live⟩ := viable
  change k ≤ fuel at cap
  have card := (liveWordSize live).2
  rw [List.toFinset_card_of_nodup nd] at card
  change ws.length + t ≤ k + 1 at card
  have fit : ¬ ws.length > fuel + 1 := by omega
  by_cases hz : fuel = 0
  · have kz : k = 0 := by omega
    subst k
    obtain ⟨_,eq,_⟩ := live
    have hm : goal ∈ ws := List.mem_toFinset.mp (by rw [eq]; simp)
    simp [dagLocal, fit, hm]
  by_cases tight : ws.length = fuel + 1
  · have ht : t = 0 := by omega
    subst t
    have dir := dagPartitionLive (directed := true) masked live (fun _ => rfl)
    have noChart : chart.any (fun c => !PackedRect.rectOK1 (ws.map (chartWord c))) = false := by
      cases opt : chart with
      | none => rfl
      | some c =>
        have vt : WordViable mask goal (fuel,ws,[]) := viable
        have ok := tightChart (chartOK c opt) tight vt
        simp [ok]
    simp [dagLocal, fit, hz, tight, dir, noCut, noChart]
  · have sep := dagPartitionLive (directed := false) masked live (by simp)
    simp [dagLocal, fit, hz, tight, sep, noCut]

theorem dagInsertLength (w : Nat) (ws : List Nat) :
    (insertWord w ws).length = ws.length + 1 := by
  induction ws with
  | nil => rfl
  | cons a ws ih =>
    change (if w ≤ a then w :: a :: ws else a :: insertWord w ws).length = _
    split <;> simp [ih]

theorem dagKeepLength (keep : Bool) (w : Nat) (ws : List Nat) :
    ws.length - (if keep then 0 else 1) ≤ (keepWord keep w ws).length := by
  cases keep
  · exact List.le_length_erase
  · simp [keepWord]

theorem dagWideChild {mask token : Nat} {state child : (Nat × List Nat × List (Nat × Nat × Nat))}
    (eval : childState mask token state = some child)
    (wide : dagTooWide state.2.1.length state.1 token = true) :
    child.2.1.length > child.1 + 1 := by
  obtain ⟨fuel,ws,history⟩ := state
  let keep := token % 4
  let op := token / 4 % 3
  let i := token / (4 * 3 * 64)
  let j := token / (4 * 3) % 64
  let x := ws.getD i 0
  let y := ws.getD j 0
  let z := if op == 0 then x &&& y else if op == 1 then x ||| y else mask ^^^ x
  let a := keep.testBit 0
  let b := op == 2 || keep.testBit 1
  let rest := keepWord b y (keepWord a x ws)
  let bad : Bool := fuel == 0 || j ≥ ws.length || (if op == 2 then i != j || keep ≥ 2 else i ≥ j)
  let stale : Bool := z == 0 || z == mask || ws.contains z
  change (if bad then none else if stale then none else
    some (fuel - 1, insertWord z rest, (z,x,y) :: history)) = some child at eval
  by_cases hb : bad = true
  · simp [hb] at eval
  by_cases hs : stale = true
  · simp [hb,hs] at eval
  have eq : (fuel-1, insertWord z rest, (z,x,y) :: history) = child := by simpa [hb,hs] using eval
  rw [← eq]
  change (insertWord z rest).length > fuel - 1 + 1
  rw [dagInsertLength]
  have h1 := dagKeepLength a x ws
  have h2 := dagKeepLength b y (keepWord a x ws)
  have h : ws.length - (if a then 0 else 1) - (if b then 0 else 1) + 1 > fuel - 1 + 1 :=
    of_decide_eq_true wide
  dsimp only [rest]
  omega

theorem dagKeepMem {ws : List Nat} {x w : Nat} {keep : Bool}
    (nd : ws.Nodup) (h : w ∈ keepWord keep x ws) : w ∈ ws ∧ (keep = true ∨ w ≠ x) := by
  cases keep
  · simpa [keepWord, nd.mem_erase_iff, and_comm] using h
  · simpa [keepWord] using h

theorem dagKeepNodup {ws : List Nat} (nd : ws.Nodup) (keep : Bool) (x : Nat) :
    (keepWord keep x ws).Nodup := by
  cases keep
  · exact nd.erase x
  · exact nd

theorem dagPackedPairSound {mask goal out : Nat} {ws : List Nat} {directed : Bool}
    {pairs : List Nat} {a b : Nat} {left right : Bool}
    (nd : ws.Nodup)
    (checked : dagPackedPair mask goal (dagPackWords ws) (dagLaneMarks ws.length)
      (dagOmitted a b left right) out directed pairs = true) :
    dagPairReject mask goal directed
      (out :: keepWord right (ws.getD b 0) (keepWord left (ws.getD a 0) ws)) pairs = true := by
  obtain ⟨code,mem,verdict⟩ := List.any_eq_true.mp checked
  apply List.any_eq_true.mpr
  refine ⟨code,mem,?_⟩
  simp only [dagForceWordEq, Bool.and_eq_true, Nat.blt_eq] at verdict
  obtain ⟨⟨⟨⟨⟨⟨hp, hn⟩, neg⟩, wp⟩, wn⟩, output⟩, closure⟩ := verdict
  refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨
    Bool.and_eq_true_iff.mpr ⟨hp,hn⟩,neg⟩,List.all_eq_true.mpr ?_⟩
  intro w hw
  rcases List.mem_cons.mp hw with rfl | later
  · exact output
  have rightMem := dagKeepMem (dagKeepNodup nd left (ws.getD a 0)) later
  have leftMem := dagKeepMem nd rightMem.1
  obtain ⟨i,inside,eq⟩ := List.mem_iff_getElem.mp leftMem.1
  have atIndex : ws.getD i 0 = w := by
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem inside] using eq
  have omitted : (dagOmitted a b left right).testBit (512*i) = false := by
    have cleared (j : Nat) (keep : Bool) (h : keep = true ∨ w ≠ ws.getD j 0) :
        (if keep then 0 else 1 <<< (512*j)).testBit (512*i) = false := by
      rcases h with yes | diff
      · simp [yes]
      · have ne : i ≠ j := fun same => diff (same ▸ atIndex).symm
        cases keep <;> simp [Nat.shiftLeft_eq, Nat.testBit_two_pow, show 512*j ≠ 512*i by omega]
    simp [dagOmitted, Nat.testBit_or, cleared a left leftMem.2, cleared b right rightMem.2]
  let p := code &&& 511
  let n := code >>> 9
  let marks := dagLaneMarks ws.length
  let signal := dagPackWords ws
  have mark : marks.testBit (512*i) = true := dagMarkBits inside
  have test {j : Nat} (within : j < 512) :
      ((signal >>> j) &&& marks).testBit (512*i) = w.testBit j := by
    rw [Nat.testBit_and, Nat.testBit_shiftRight, mark, Bool.and_true,
      Nat.add_comm j, dagPackBits inside within, atIndex]
  have h := congrArg (fun word => Nat.testBit word (512*i)) (Nat.beq_eq.mp closure)
  simp only [Nat.zero_testBit] at h
  change (((if directed then (signal >>> p &&& marks) &&& ((signal >>> n &&& marks) ^^^ marks)
      else (signal >>> p &&& marks) ^^^ (signal >>> n &&& marks)) &&&
    (marks ^^^ dagOmitted a b left right)).testBit (512*i)) = false at h
  have pt := test (j := p) wp
  have nt := test (j := n) wn
  cases directed <;> cases px : w.testBit p <;> cases nx : w.testBit n <;>
    simp [px,nx,pt,nt,Nat.testBit_and,Nat.testBit_xor,mark,omitted,p,n] at h ⊢

theorem dagEarlyOpen {mask goal a b op keep out : Nat} {state child : (Nat × List Nat × List (Nat × Nat × Nat))}
    (masked : Masked mask goal) (viable : WordViable mask goal child)
    (parent : state.2.1.Nodup) (eval : dagDirectChild mask state a b op keep
      (state.2.1.getD a 0) (state.2.1.getD b 0) out = some child) (pairs : List Nat) :
    dagPackedPair mask goal (dagPackWords state.2.1) (dagLaneMarks state.2.1.length)
      (dagOmitted a b (keep.testBit 0) (op == 2 || keep.testBit 1)) out
      (dagSizeFloor state.2.1.length op keep == (state.1-1)+1) pairs = false := by
  obtain ⟨fuel,ws,history⟩ := state
  let x := ws.getD a 0
  let y := ws.getD b 0
  apply Bool.eq_false_iff.mpr
  intro closed
  have closed := dagPackedPairSound parent closed
  let bad : Bool := fuel == 0 || b ≥ ws.length || (if op == 2 then a != b || keep ≥ 2 else a ≥ b)
  let stale : Bool := out == 0 || out == mask || ws.contains out
  let bank := dagKept ws op keep x y
  change (if bad then none else if stale then none else
    some (fuel-1, insertWord out bank, (out,x,y)::history)) = some child at eval
  by_cases h : bad = true
  · simp [h] at eval
  by_cases h' : stale = true
  · simp [h,h'] at eval
  have eq : (fuel-1,insertWord out bank,(out,x,y)::history) = child := by simpa [h,h'] using eval
  subst child
  obtain ⟨nd,k,t,cap,live⟩ := viable
  change k ≤ fuel-1 at cap
  have size := (liveWordSize live).2
  change (insertWord out bank : List Nat).toFinset.card + t ≤ k+1 at size
  rw [List.toFinset_card_of_nodup nd, dagInsertLength] at size
  have same : (out::bank).toFinset = (insertWord out bank).toFinset := by
    ext w
    simp only [List.mem_toFinset, List.mem_cons, insertWordMem]
  have openBank := dagPairsOpen (pairs := pairs)
    (directed := dagSizeFloor ws.length op keep == (fuel-1)+1) masked (show LiveWord mask goal k t (out::bank).toFinset by rwa [same])
  have available : (dagSizeFloor ws.length op keep == (fuel-1)+1) = true → t = 0 := by
    intro directed
    have exactBudget := beq_iff_eq.mp directed
    have first := dagKeepLength (keep.testBit 0) x ws
    have second := dagKeepLength (op == 2 || keep.testBit 1) y (keepWord (keep.testBit 0) x ws)
    change dagSizeFloor ws.length op keep = (fuel-1)+1 at exactBudget
    unfold dagSizeFloor at exactBudget
    dsimp only [bank, dagKept] at size
    omega
  have refuses := openBank available
  exact Bool.noConfusion (closed.symm.trans refuses)

theorem dagChildAt {mask goal : Nat} {chart : Option ({ rows : List Nat // rows.length = 24 })}
    {cut : ((Nat × List Nat × List (Nat × Nat × Nat)) → Bool)} {ref : Nat → (Nat × List Nat × List (Nat × Nat × Nat)) → Bool} {state child : (Nat × List Nat × List (Nat × Nat × Nat))} {sample : (Nat × Nat)} {tags : List (Nat × Nat)} {a b op keep : Nat}
    (checked : dagCheckChildren mask goal chart cut ref state sample tags = true)
    (ha : a < state.2.1.length)
    (legal : (a = b ∧ op = 2 ∧ keep < 2) ∨ (a < b ∧ b < state.2.1.length ∧ op < 2 ∧ keep < 4))
    (eval : childState mask (gateToken a b op keep) state = some child)
    (masked : Masked mask goal) (viable : WordViable mask goal child) (nd : state.2.1.Nodup)
    (openChild : dagLocal mask goal chart cut child = false) :
    ref (gateToken a b op keep) child = true := by
  have narrow : dagTooWide state.2.1.length state.1 (gateToken a b op keep) = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    have tooMany := dagWideChild eval h
    obtain ⟨f,w,path⟩ := child
    simp [dagLocal, tooMany] at openChild
  simp only [dagCheckChildren, dagForceCacheEq, dagForceWordEq, dagCountSignsEq,
    Bool.and_eq_true, decide_eq_true_eq] at checked
  have width := checked.1.1
  have atA := treeBlock_at checked.2 (i := a) (Nat.zero_le _) (by simpa using ha)
  rcases Bool.and_eq_true_iff.mp atA with ⟨unary,binary⟩
  rcases legal with ⟨rfl,rfl,hk⟩ | ⟨ab,hb,hop,hk⟩
  · have atKeep := treeBlock_at unary (i := keep) (Nat.zero_le _) (by simpa using hk)
    have fields := dagDirectChildEq (mask := mask) (state := state) (a := a) (b := a) (op := 2)
      (keep := keep) (by omega) (by decide) (by omega)
    have direct := fields.trans eval
    have early := dagEarlyOpen masked viable nd direct
    rcases child with ⟨fuel,ws,history⟩
    simpa only [narrow,Bool.false_eq_true,ite_false,fields,eval,dagForceWordsEq,early,openChild,Bool.or_false] using atKeep
  · have atB := treeBlock_at binary (i := b) (by omega) (by omega)
    have atOp := treeBlock_at atB (i := op) (Nat.zero_le _) (by simpa using hop)
    have atKeep := treeBlock_at atOp (i := keep) (Nat.zero_le _) (by simpa using hk)
    have fields := dagDirectChildEq (mask := mask) (state := state) (a := a) (b := b) (op := op)
      (keep := keep) (by omega) (by omega) hk
    have direct := fields.trans eval
    have early := dagEarlyOpen masked viable nd direct
    rcases child with ⟨fuel,ws,history⟩
    simpa only [narrow,Bool.false_eq_true,ite_false,fields,eval,dagForceWordsEq,early,openChild,Bool.or_false] using atKeep

theorem readWordMasked {mask : Nat} {ws : List Nat}
    (all : ∀ w ∈ ws, Masked mask w) (i : Nat) : Masked mask (ws.getD i 0) := by
  simp only [List.getD_eq_getElem?_getD]
  cases h : ws[i]? with
  | none => simp [Masked]
  | some w => exact all w (List.mem_of_getElem? h)

theorem childStateData {mask token : Nat} {state child : (Nat × List Nat × List (Nat × Nat × Nat))}
    (eval : childState mask token state = some child)
    (masked : ∀ w ∈ state.2.1, Masked mask w) :
    child.1 < state.1 ∧ ∀ w ∈ child.2.1, Masked mask w := by
  obtain ⟨fuel,ws,history⟩ := state
  let keep := token % 4
  let op := token / 4 % 3
  let a := token / (4 * 3 * 64)
  let b := token / (4 * 3) % 64
  let x := ws.getD a 0
  let y := ws.getD b 0
  let z := if op == 0 then x &&& y else if op == 1 then x ||| y else mask ^^^ x
  let rest := keepWord (op == 2 || keep.testBit 1) y (keepWord (keep.testBit 0) x ws)
  let bad : Bool := fuel == 0 || b ≥ ws.length || (if op == 2 then a != b || keep ≥ 2 else a ≥ b)
  let stale : Bool := z == 0 || z == mask || ws.contains z
  change (if bad then none else if stale then none else
    some (fuel - 1, insertWord z rest, (z,x,y) :: history)) = some child at eval
  by_cases hb : bad = true
  · simp [hb] at eval
  by_cases hs : stale = true
  · simp [hb,hs] at eval
  have eq : (fuel-1, insertWord z rest, (z,x,y) :: history) = child := by simpa [hb,hs] using eval
  subst child
  have pos : 0 < fuel := by
    by_contra! h
    have he : fuel = 0 := by omega
    simp [bad, he] at hb
  refine ⟨by dsimp; omega,?_⟩
  have read (i : Nat) : AvailableWord mask ws (ws.getD i 0) := by
    simp only [List.getD_eq_getElem?_getD]
    cases h : ws[i]? with
    | none => exact Or.inl rfl
    | some a => exact Or.inr (Or.inr (List.mem_of_getElem? h))
  have hm : Masked mask z := by
    apply maskedGate masked
    unfold z
    split
    · exact Or.inr ⟨x,y,read _,read _,Or.inl rfl⟩
    split
    · exact Or.inr ⟨x,y,read _,read _,Or.inr rfl⟩
    · exact Or.inl ⟨x,read _,rfl⟩
  intro w hw
  rcases insertWordMem.mp hw with rfl | other
  · exact hm
  · apply masked w
    apply keepSubset (keep.testBit 0) x ws w
    exact keepSubset (op == 2 || keep.testBit 1) y _ w other

def DagMovesOK (mask goal : Nat) (width : Nat) (moves : Array (List (List (Nat × Nat) × List (Nat × Nat)))) : Prop :=
  ∀ (i : Nat) (m : (List (List (Nat × Nat) × List (Nat × Nat)))), moves[i]? = some m →
    ∃ select : Fin width → Fin width, DagAuto mask goal select ∧
      ∀ w, Masked mask w → mixMove m w = relabel select w

def dagMoves (cert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin width → Fin width) × (Fin width → Fin width)))) : Array (List (List (Nat × Nat) × List (Nat × Nat))) := (cert.map Prod.fst).toArray

def dagMoveRecordProps {width : Nat} (mask goal : Nat) (entry : ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin width → Fin width) × (Fin width → Fin width))) : Prop :=
  let (move, select, inverse) := entry
  (∀ i, inverse (select i) = i) ∧ (∀ i, select (inverse i) = i) ∧
    (mask &&& fullMask width = mask) ∧ (goal &&& mask = goal) ∧
    (∀ i : Fin width, mask.testBit i.val = true →
      mixMove move (2 ^ i.val) = 2 ^ (inverse i).val) ∧
    mixMove move mask = mask ∧ mixMove move goal = goal

def dagMoveRecordOK {width : Nat} (mask goal : Nat) (entry : ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin width → Fin width) × (Fin width → Fin width))) : Bool :=
  let (move, select, inverse) := entry
  decide ((∀ i, inverse (select i) = i) ∧ (∀ i, select (inverse i) = i) ∧
    (mask &&& fullMask width = mask) ∧ (goal &&& mask = goal) ∧
    (∀ i : Fin width, mask.testBit i.val = true →
      mixMove move (2 ^ i.val) = 2 ^ (inverse i).val) ∧
    mixMove move mask = mask ∧ mixMove move goal = goal)

theorem dagMoveRecordSpec {width : Nat} {mask goal : Nat} {entry : ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin width → Fin width) × (Fin width → Fin width))}
    (ok : dagMoveRecordOK mask goal entry = true) : dagMoveRecordProps mask goal entry := by
  rcases entry with ⟨move,select,inverse⟩
  unfold dagMoveRecordProps
  exact of_decide_eq_true ok

theorem dagMovesOfCheck {width : Nat} {mask goal : Nat} {cert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin width → Fin width) × (Fin width → Fin width)))}
    (ok : cert.all (dagMoveRecordOK mask goal) = true) :
    DagMovesOK mask goal width (dagMoves cert) := by
  intro i m get
  simp only [dagMoves, List.getElem?_toArray, List.getElem?_map] at get
  cases e : cert[i]? with
  | none => simp [e] at get
  | some entry =>
    have eq : entry.1 = m := by simpa [e] using get
    rcases entry with ⟨move,select,inverse⟩
    obtain ⟨left,right,bm,gm,basis,mm,mg⟩ :=
      dagMoveRecordSpec (List.all_eq_true.mp ok _ (List.mem_of_getElem? e))
    subst m
    exact ⟨select, dagAutoFromMove left right bm gm basis mm mg⟩

theorem dagLinked {mask goal : Nat} {width count : Nat} {states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))}
    {moves : Array (List (List (Nat × Nat) × List (Nat × Nat)))} {links : (Nat → Nat → Option (Nat × Nat))} {parent token : Nat} {state : (Nat × List Nat × List (Nat × Nat × Nat))}
    (bounds : Masked (fullMask width) mask)
    (valid : DagMovesOK mask goal width moves)
    (masked : ∀ w ∈ state.2.1, Masked mask w)
    (ok : dagRef count states moves links parent token state = true)
    {k t : Nat} (live : LiveWord mask goal k t state.2.1.toFinset) :
    ∃ i saved, i < count ∧ states i = some saved ∧ saved.1 = state.1 ∧
      LiveWord mask goal k t saved.2.1.toFinset := by
  unfold dagRef at ok
  split at ok
  · contradiction
  next destination auto h =>
    have hd := Nat.blt_eq.mp (Bool.and_eq_true_iff.mp ok).1
    have finish := (Bool.and_eq_true_iff.mp ok).2
    cases eq : states destination with
    | none => simp [eq] at finish
    | some saved =>
      simp only [eq, Bool.and_eq_true, beq_iff_eq] at finish
      refine ⟨destination,saved,hd,eq,finish.1,?_⟩
      have last := finish.2
      split at last
      · have same : saved.2.1 = state.2.1 := beq_iff_eq.mp last
        rwa [same]
      · split at last
        · contradiction
        next m hm =>
          obtain ⟨select,auto,agree⟩ := valid _ _ hm
          have same : saved.2.1 = dagMoveWords m state.2.1 := beq_iff_eq.mp last
          rw [same, dagMoveSet (fun w hw => agree w (masked w hw))]
          exact liveMaskedImage auto bounds live (fun w hw => masked _ (List.mem_toFinset.mp hw))

theorem dagAllNodes {mask goal : Nat} {width fuel count : Nat}
    {stock : List Nat} {chart : Option ({ rows : List Nat // rows.length = 24 })}
    {cut : ((Nat × List Nat × List (Nat × Nat × Nat)) → Bool)} {forest : (Nat → Nat × Nat)} {moves : Array (List (List (Nat × Nat) × List (Nat × Nat)))} {links : (Nat → Nat → Option (Nat × Nat))} {sample : (Nat × Nat)}
    {tags : Nat → List (Nat × Nat)}
    (maskBounds : Masked (fullMask width) mask)
    (goalMask : Masked mask goal)
    (chartOK : ∀ c, chart = some c → ChartOK goal c)
    (cutSound : ∀ s, WordViable mask goal s → cut s = false)
    (autos : DagMovesOK mask goal width moves)
    (verified : treeBlock 0 count (dagCheckNode mask goal chart cut count
      (dagTrace mask stock fuel forest) moves links sample tags) = true):
    ∀ cap i saved, i < count → dagTrace mask stock fuel forest i = some saved →
      saved.1 = cap → ∀ k t, k ≤ cap → ¬LiveWord mask goal k t saved.2.1.toFinset := by
  intro cap
  induction cap using Nat.strong_induction_on with
  | ind cap ih =>
    intro i s iBound stateEq sFuel k t kBound live
    rcases s with ⟨remaining, words, history⟩
    let s : (Nat × List Nat × List (Nat × Nat × Nat)) := (remaining, words, history)
    let states := dagTrace mask stock fuel forest
    change states i = some s at stateEq
    have checked := treeBlock_at verified (Nat.zero_le i) (by simpa using iBound)
    change dagCheckNode mask goal chart cut count states moves links sample tags i = true at checked
    simp only [dagCheckNode, stateEq, dagForceWordsEq, Bool.and_eq_true] at checked
    obtain ⟨nd,masked⟩ := dagStateOKSpec checked.1
    have ok := checked.2
    have viable : WordViable mask goal s := ⟨nd,k,t,sFuel ▸ kBound,live⟩
    have scanned := ok
    simp only [dagCheckChildren, Bool.and_eq_true, decide_eq_true_eq] at scanned
    have wide := scanned.1.1
    have absent := scanned.1.2
    rcases wordProgress wide viable with hit | ⟨child, possible, cv⟩
    · simpa [hit] using absent
    obtain ⟨a,b,op,keep,ha,legal,eval⟩ := possible
    have r := dagChildAt ok ha legal eval goalMask cv nd (dagLocalOpen goalMask chartOK cv (cutSound _ cv))
    have ⟨less,cm⟩ := childStateData eval masked
    have below : child.1 < cap := sFuel ▸ less
    obtain ⟨_,k',t',fits,clive⟩ := cv
    obtain ⟨j,dest,bound,restore,fuelEq,tail⟩ :=
      dagLinked maskBounds autos cm r clive
    exact ih child.1 below j dest bound restore fuelEq k' t' fits tail

theorem lowerDag {mask goal : Nat} {width fuel count : Nat}
    {stock : List Nat} {chart : Option ({ rows : List Nat // rows.length = 24 })}
    {forest : (Nat → Nat × Nat)} {moves : Array (List (List (Nat × Nat) × List (Nat × Nat)))} {links : (Nat → Nat → Option (Nat × Nat))} {sample : (Nat × Nat)}
    {tags : Nat → List (Nat × Nat)}
    {bounds : List (Nat × List Nat × Nat × Nat)} {witnesses : List (Nat × Nat × Nat)}
    (maskBounds : Masked (fullMask width) mask)
    (goalMask : Masked mask goal) (proper : properWord mask goal)
    (chartOK : ∀ c, chart = some c → ChartOK goal c)
    (autos : DagMovesOK mask goal width moves)
    (stockMasked : ∀ w ∈ stock, Masked mask w) (stockNd : stock.Nodup)
    (essential : witnesses.all (essentialB mask goal stock) = true)
    (known : Known bounds) (submasks : ∀ b ∈ bounds, mask &&& b.1 = b.1)
    (rootCheck : dagCheckRoots mask goal chart (dagKnownCloses goal bounds) witnesses
      (dagRef count (dagTrace mask stock fuel forest) moves links 0)
      stock fuel = true)
    (nodeCheck : treeBlock 0 count (dagCheckNode mask goal chart (dagKnownCloses goal bounds)
      count (dagTrace mask stock fuel forest) moves links sample tags) = true) :
    Lower mask stock goal (fuel+1) := by
  intro values build hit
  by_contra! small
  obtain ⟨k,t,S,hk,live,sub⟩ := extractWordLive stockMasked build hit proper
  have included : S ⊆ stock.toFinset := fun w hw => List.mem_toFinset.mpr (sub w hw)
  obtain ⟨token,tokenBound,eq⟩ := rootToken stock S
  rw [Finset.inter_eq_right.mpr included] at eq
  let state := rootState stock fuel token
  have eq' : state.2.1.toFinset = S := eq
  have v : WordViable mask goal state := by
    refine ⟨(rootWordSublist stock token).nodup stockNd,k,t,?_,?_⟩
    · change k ≤ fuel
      omega
    · rwa [eq']
  have cutOpen (s : (Nat × List Nat × List (Nat × Nat × Nat))) (h : WordViable mask goal s) : dagKnownCloses goal bounds s = false := by
    rw [dagKnownClosesEq]
    exact knownClosesSound known submasks h
  have openRoot := dagLocalOpen goalMask chartOK v (cutOpen _ v)
  have allowed : dagAllowedRoot witnesses state.2.1 = true := by
    apply List.all_eq_true.mpr
    intro entry mem
    apply List.contains_iff_mem.mpr
    rw [← List.mem_toFinset, eq']
    exact essentialRequired (List.all_eq_true.mp essential entry mem) sub live
  have checked := treeBlock_at rootCheck (Nat.zero_le token) (by simpa using tokenBound)
  change (!dagAllowedRoot witnesses state.2.1 || dagLocal mask goal chart (dagKnownCloses goal bounds) state ||
    dagRef count (dagTrace mask stock fuel forest) moves links 0 token state) = true at checked
  simp only [allowed,openRoot,Bool.not_true,Bool.false_or] at checked
  have finish := dagAllNodes maskBounds goalMask chartOK cutOpen autos nodeCheck
  have fits : k ≤ fuel := by omega
  have still : LiveWord mask goal k t state.2.1.toFinset := by rwa [eq']
  have stateMask : ∀ w ∈ state.2.1, Masked mask w := by
    intro w hw
    exact stockMasked _ ((rootWordSublist stock token).subset hw)
  obtain ⟨i,s,hi,restore,cap,plan⟩ := dagLinked maskBounds autos stateMask checked still
  exact finish fuel i s hi restore cap k t fits plan

def dagLookupLinks (index data indexWidth sizeBits tokenBits destinationBits autoBits trials : Nat) :
    (Nat → Nat → Option (Nat × Nat)) := fun parent token =>
  let entry := unpack index indexWidth parent
  let size := entry &&& ((1 <<< sizeBits) - 1)
  let offset := entry >>> sizeBits
  let width := tokenBits + destinationBits + autoBits
  (Nat.rec (motive := fun _ => Nat → Nat → Option (Nat × Nat)) (fun _ _ => none)
    (fun _ next lo hi =>
      if Nat.blt lo hi then
        let mid := (lo+hi)/2
        let code := unpack data width mid
        let key := code &&& ((1 <<< tokenBits) - 1)
        if Nat.beq token key then
          some ((code >>> tokenBits) &&& ((1 <<< destinationBits) - 1),
            code >>> (tokenBits + destinationBits))
        else if Nat.blt token key then next lo mid else next (mid+1) hi
      else none) trials) offset (offset+size)

def projectDAGStock (mask : Nat) (source : List Nat) (indices : List Nat) : List Nat :=
  List.rec [] (fun i _ rest => (mask &&& source.getD i 0) :: rest) indices

theorem stockMaskedOfCheck {mask : Nat} {stock : List Nat}
    (h : stock.all (fun w => w &&& mask == w) = true) :
    ∀ w ∈ stock, Masked mask w := by
  intro w hw
  exact beq_iff_eq.mp (List.all_eq_true.mp h w hw)

theorem suppliesOfCheck {oldMask : Nat} {old new : List Nat} {rename : Nat → Nat}
    (h : new.all (fun w => availableB oldMask old (rename w)) = true) :
    ∀ w ∈ new, AvailableWord oldMask old (rename w) := by
  intro w hw
  exact availableB_spec.mp (List.all_eq_true.mp h w hw)

def dagShift (mask : Nat) (move : (List (List (Nat × Nat) × List (Nat × Nat)))) (word : Nat) : Nat :=
  mixMove move (word &&& mask)

def dagShiftUnique (mask : Nat) (move : (List (List (Nat × Nat) × List (Nat × Nat)))) : Nat → Nat → Bool :=
  Nat.rec (fun _ => true) (fun i next occupied =>
    if mask.testBit i then
      dagForceWord (mixMove move (2^i)) (fun col =>
        Nat.beq (col &&& occupied) 0 && dagForceWord (occupied ||| col) next)
    else next occupied)

theorem dagShiftLinear (mask : Nat) (move : (List (List (Nat × Nat) × List (Nat × Nat)))) : BitLinear (dagShift mask move) := by
  apply bitLinearComp (mixMoveLinear move)
  simpa using bitLinearRight mask 0

theorem dagShiftBasis (mask : Nat) (move : (List (List (Nat × Nat) × List (Nat × Nat)))) (i : Nat) :
    dagShift mask move (2 ^ i) = if mask.testBit i then mixMove move (2^i) else 0 := by
  have select : 2 ^ i &&& mask = if mask.testBit i then 2^i else 0 := by
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases same : i = j
    · subst j
      simp only [Nat.testBit_and, Nat.testBit_two_pow, decide_true, Bool.true_and]
      cases mask.testBit i <;> simp
    · cases h : mask.testBit i <;> simp [Nat.testBit_and, Nat.testBit_two_pow, same, h]
  rw [dagShift, select]
  split
  · rfl
  · apply Nat.eq_of_testBit_eq
    intro j
    apply Bool.eq_iff_iff.mpr
    rw [mixMoveLinear]
    simp

theorem dagShiftUniqueSpec {mask : Nat} {move : (List (List (Nat × Nat) × List (Nat × Nat)))} {n : Nat} {occupied : Nat}
    (ok : dagShiftUnique mask move n occupied = true) :
    (∀ j < n, ∀ b, (dagShift mask move (2^j)).testBit b = true → occupied.testBit b = false) ∧
    (∀ j < n, ∀ k < n, ∀ b, (dagShift mask move (2^j)).testBit b = true →
      (dagShift mask move (2^k)).testBit b = true → j = k) := by
  induction n generalizing occupied with
  | zero => simp
  | succ n ih =>
    let col := mixMove move (2^n)
    change (if mask.testBit n then dagForceWord col (fun w =>
      Nat.beq (w &&& occupied) 0 && dagForceWord (occupied ||| w) (dagShiftUnique mask move n))
      else dagShiftUnique mask move n occupied) = true at ok
    cases active : mask.testBit n
    · simp [active,dagForceWordEq] at ok
      obtain ⟨existing,unique⟩ := ih ok
      have dead : dagShift mask move (2^n) = 0 := by simp [dagShiftBasis,active]
      refine ⟨?_,?_⟩
      · intro j hj b h
        by_cases same : j = n
        · simp [same,dead] at h
        · exact existing j (by omega) b h
      · intro j hj k hk b a c
        by_cases e : j = n
        · simp [e,dead] at a
        by_cases e' : k = n
        · simp [e',dead] at c
        exact unique j (by omega) k (by omega) b a c
    · simp only [active,ite_true,dagForceWordEq,Bool.and_eq_true] at ok
      have disjoint := Nat.beq_eq.mp ok.1
      obtain ⟨existing,unique⟩ := ih ok.2
      have colEq : dagShift mask move (2^n) = col := by simp [dagShiftBasis,active,col]
      have old {j b : Nat} (hj : j < n) (h : (dagShift mask move (2^j)).testBit b = true) :
          occupied.testBit b = false ∧ col.testBit b = false := by
        simpa [Nat.testBit_or, Bool.or_eq_false_iff] using existing j hj b h
      refine ⟨?_,?_⟩
      · intro j hj b h
        by_cases same : j = n
        · rw [same,colEq] at h
          have bit := congrArg (fun w => Nat.testBit w b) disjoint
          simpa [Nat.testBit_and,h] using bit
        · exact (old (by omega) h).1
      · intro j hj k hk b a c
        by_cases e : j = n
        · by_cases e' : k = n
          · exact e.trans e'.symm
          · rw [e,colEq,(old (by omega) c).2] at a
            contradiction
        by_cases e' : k = n
        · rw [e',colEq,(old (by omega) a).2] at c
          contradiction
        exact unique j (by omega) k (by omega) b a c

theorem dagShiftGates {mask : Nat} {move : (List (List (Nat × Nat) × List (Nat × Nat)))} {width : Nat}
    (bounded : Masked (fullMask width) mask) (checked : dagShiftUnique mask move width 0 = true) :
    (∀ a b, dagShift mask move (a &&& b) = dagShift mask move a &&& dagShift mask move b) ∧
    (∀ a b, dagShift mask move (a ||| b) = dagShift mask move a ||| dagShift mask move b) ∧
    (∀ a b, dagShift mask move (a ^^^ b) = dagShift mask move a ^^^ dagShift mask move b) := by
  let f := dagShift mask move
  have lin := dagShiftLinear mask move
  have uniq {j k i : Nat} (hj : (f (2^j)).testBit i = true) (hk : (f (2^k)).testBit i = true) : j = k := by
    have within {m : Nat} (a : (f (2^m)).testBit i = true) : m < width := by
      by_contra! big
      have eq := congrArg (fun w => Nat.testBit w m) bounded
      have zero : mask.testBit m = false := by
        simpa [Masked,fullMask,Nat.testBit_and,Nat.testBit_two_pow_sub_one,show ¬m < width by omega] using eq.symm
      simp [f,dagShiftBasis,zero] at a
    exact (dagShiftUniqueSpec checked).2 j (within hj) k (within hk) i hj hk
  refine ⟨?_,?_,?_⟩
  · intro a b
    apply Nat.eq_of_testBit_eq; intro i
    apply Bool.eq_iff_iff.mpr
    rw [Nat.testBit_and, Bool.and_eq_true, lin, lin, lin]
    constructor
    · rintro ⟨j,hj,h⟩
      rw [Nat.testBit_and, Bool.and_eq_true] at hj
      exact ⟨⟨j,hj.1,h⟩,⟨j,hj.2,h⟩⟩
    · rintro ⟨⟨j,hj,q⟩,⟨k,hk,r⟩⟩
      have same := uniq q r
      subst k
      exact ⟨j,by simp [Nat.testBit_and,hj,hk],q⟩
  · intro a b
    apply Nat.eq_of_testBit_eq; intro i
    apply Bool.eq_iff_iff.mpr
    rw [lin (a ||| b) i, Nat.testBit_or, Bool.or_eq_true, lin a i, lin b i]
    simp only [Nat.testBit_or, Bool.or_eq_true]
    constructor
    · rintro ⟨j,(left | right),same⟩
      · exact Or.inl ⟨j,left,same⟩
      · exact Or.inr ⟨j,right,same⟩
    · rintro (⟨j,left,same⟩ | ⟨j,right,same⟩)
      · exact ⟨j,Or.inl left,same⟩
      · exact ⟨j,Or.inr right,same⟩
  · intro a b
    apply Nat.eq_of_testBit_eq; intro i
    have l := lin a i
    have r := lin b i
    have v := lin (a ^^^ b) i
    cases pa : (f a).testBit i <;> cases pb : (f b).testBit i
    · rw [Nat.testBit_xor,pa,pb]
      apply Bool.eq_false_iff.mpr
      intro yes
      obtain ⟨j,hj,h⟩ := v.mp yes
      have disj : a.testBit j = true ∨ b.testBit j = true := by
        rw [Nat.testBit_xor] at hj
        cases aj : a.testBit j <;> cases bj : b.testBit j <;> simp [aj,bj] at hj ⊢
      rcases disj with da | db
      · have := l.mpr ⟨j,da,h⟩
        change (f a).testBit i = true at this
        simp [pa] at this
      · have := r.mpr ⟨j,db,h⟩
        change (f b).testBit i = true at this
        simp [pb] at this
    · rw [Nat.testBit_xor,pa,pb]
      apply v.mpr
      obtain ⟨j,hj,h⟩ := r.mp pb
      have notA : a.testBit j = false := Bool.eq_false_iff.mpr (fun yes => by
        have := l.mpr ⟨j,yes,h⟩
        change (f a).testBit i = true at this
        simp [pa] at this)
      exact ⟨j,by simp [Nat.testBit_xor,notA,hj],h⟩
    · rw [Nat.testBit_xor,pa,pb]
      apply v.mpr
      obtain ⟨j,hj,h⟩ := l.mp pa
      have notB : b.testBit j = false := Bool.eq_false_iff.mpr (fun yes => by
        have := r.mpr ⟨j,yes,h⟩
        change (f b).testBit i = true at this
        simp [pb] at this)
      exact ⟨j,by simp [Nat.testBit_xor,hj,notB],h⟩
    · rw [Nat.testBit_xor,pa,pb]
      apply Bool.eq_false_iff.mpr
      intro yes
      obtain ⟨j,hj,h⟩ := v.mp yes
      obtain ⟨a',ha,q⟩ := l.mp pa
      obtain ⟨b',hb,r⟩ := r.mp pb
      have ea := uniq h q
      have eb := uniq h r
      rw [← ea] at ha
      rw [← eb] at hb
      simp [Nat.testBit_xor,ha,hb] at hj

def dagShiftCheck (width mask goal oldMask oldGoal : Nat) (stock old : List Nat) (move : (List (List (Nat × Nat) × List (Nat × Nat)))) : Bool :=
  Nat.beq (mask &&& fullMask width) mask && dagShiftUnique mask move width 0 &&
    Nat.beq (dagShift mask move mask) oldMask && Nat.beq (dagShift mask move goal) oldGoal &&
    stock.all (fun w => availableB oldMask old (dagShift mask move w))

theorem dagShiftLower {width mask goal oldMask oldGoal : Nat} {stock old : List Nat} {min : Nat}
    (move : (List (List (Nat × Nat) × List (Nat × Nat)))) (origin : Lower oldMask old oldGoal min)
    (ok : dagShiftCheck width mask goal oldMask oldGoal stock old move = true) :
    Lower mask stock goal min := by
  simp only [dagShiftCheck,Bool.and_eq_true,Nat.beq_eq] at ok
  obtain ⟨⟨⟨⟨bounded,unique⟩,masks⟩,goals⟩,supply⟩ := ok
  obtain ⟨andG,orG,xorG⟩ := dagShiftGates bounded unique
  have zero : dagShift mask move 0 = 0 := by
    apply Nat.eq_of_testBit_eq
    intro i
    apply Bool.eq_iff_iff.mpr
    rw [dagShiftLinear]
    simp
  apply lowerMap (dagShift mask move) zero masks (fun w => by rw [xorG,masks]) andG orG (suppliesOfCheck supply)
  rwa [goals]

def moveSchedule (stages : Array (List (Nat × Nat) × List (Nat × Nat))) (indices : List Nat) : (List (List (Nat × Nat) × List (Nat × Nat))) :=
  List.rec [] (fun i _ rest => stages[i]?.getD ([],[]) :: rest) indices

def hcsGateVal {rows : Nat} (bank : List (BitVec rows)) (g : PEqualNP.CircuitLowerBounds.Gate) :
    BitVec rows :=
  let args := g.inputs.map fun i => bank.getD i 0
  match g.op with
  | PEqualNP.CircuitLowerBounds.GateOp.and => args.foldr (· &&& ·) (BitVec.allOnes rows)
  | PEqualNP.CircuitLowerBounds.GateOp.or => args.foldr (· ||| ·) 0
  | PEqualNP.CircuitLowerBounds.GateOp.not => ~~~(args.headD 0)
  | _ => 0

def hcsStep {rows : Nat} (bank : List (BitVec rows)) (g : PEqualNP.CircuitLowerBounds.Gate) :
    List (BitVec rows) :=
  bank ++ [hcsGateVal bank g]

theorem hcsGetDBit {rows : Nat} (bank : List (BitVec rows)) (i : Nat) (k : Nat) :
    (bank.getD k 0).getLsbD i = (bank.map fun w => w.getLsbD i).getD k false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases bank[k]? <;> simp

theorem hcsAndBit {rows : Nat} (xs : List (BitVec rows)) (i : Fin rows) :
    (xs.foldr (· &&& ·) (BitVec.allOnes rows)).getLsbD i.val = (xs.map fun w => w.getLsbD i.val).all id := by
  induction xs with
  | nil => simp [i.isLt]
  | cons a t ih => simp only [List.foldr_cons, BitVec.getLsbD_and, List.map_cons, List.all_cons, id_eq, ih]

theorem hcsOrBit {rows : Nat} (xs : List (BitVec rows)) (i : Fin rows) :
    (xs.foldr (· ||| ·) 0).getLsbD i.val = (xs.map fun w => w.getLsbD i.val).any id := by
  induction xs with
  | nil => simp
  | cons a t ih => simp only [List.foldr_cons, BitVec.getLsbD_or, List.map_cons, List.any_cons, id_eq, ih]

theorem hcsGateBit {rows : Nat} (bank : List (BitVec rows)) (i : Fin rows)
    (g : PEqualNP.CircuitLowerBounds.Gate)
    (hop : g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or,
      PEqualNP.CircuitLowerBounds.GateOp.not} : Set PEqualNP.CircuitLowerBounds.GateOp)) :
    (hcsGateVal bank g).getLsbD i.val =
      g.op.eval (g.inputs.map fun k => (bank.map fun w => w.getLsbD i.val).getD k false) := by
  obtain ⟨op, ins⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with rfl | rfl | rfl
  · simp only [hcsGateVal, PEqualNP.CircuitLowerBounds.GateOp.eval, hcsAndBit, List.map_map]
    congr 1
    apply List.map_congr_left
    intro k _
    exact hcsGetDBit bank i.val k
  · simp only [hcsGateVal, PEqualNP.CircuitLowerBounds.GateOp.eval, hcsOrBit, List.map_map]
    congr 1
    apply List.map_congr_left
    intro k _
    exact hcsGetDBit bank i.val k
  · simp only [hcsGateVal, PEqualNP.CircuitLowerBounds.GateOp.eval, BitVec.getLsbD_not, i.isLt,
      decide_true, Bool.true_and]
    cases ins with
    | nil => simp
    | cons k _ => simp only [List.map_cons, List.headD_cons, hcsGetDBit]

theorem hcsFoldBits {rows : Nat} (bank : List (BitVec rows)) (i : Fin rows)
    (gs : List PEqualNP.CircuitLowerBounds.Gate)
    (hfan : ∀ g ∈ gs, g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or,
      PEqualNP.CircuitLowerBounds.GateOp.not} : Set PEqualNP.CircuitLowerBounds.GateOp) ∧
      g.inputs.length ≤ 2) :
    (gs.foldl hcsStep bank).map (fun w => w.getLsbD i.val) =
      gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun k => w.getD k false)])
        (bank.map fun w => w.getLsbD i.val) := by
  induction gs generalizing bank with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons]
    have hstep : (hcsStep bank g).map (fun w => w.getLsbD i.val) =
        (bank.map fun w => w.getLsbD i.val) ++
          [g.op.eval (g.inputs.map fun k => (bank.map fun w => w.getLsbD i.val).getD k false)] := by
      simp only [hcsStep, List.map_append, List.map_cons, List.map_nil,
        hcsGateBit bank i g (hfan g List.mem_cons_self).1]
    rw [ih (hcsStep bank g) (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg')), hstep]

theorem hcsGateWord {rows : Nat} (bank : List (BitVec rows))
    (g : PEqualNP.CircuitLowerBounds.Gate)
    (hop : g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or,
      PEqualNP.CircuitLowerBounds.GateOp.not} : Set PEqualNP.CircuitLowerBounds.GateOp))
    (hlen : g.inputs.length ≤ 2) :
    GateWord (fullMask rows) (bank.map BitVec.toNat) (hcsGateVal bank g).toNat := by
  obtain ⟨op, ins⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  have zeroAv : AvailableWord (fullMask rows) (bank.map BitVec.toNat) 0 := Or.inl rfl
  have maskAv : AvailableWord (fullMask rows) (bank.map BitVec.toNat) (fullMask rows) :=
    Or.inr (Or.inl rfl)
  rcases hop with rfl | rfl | rfl
  · cases ins with
    | nil => exact gateOfAvailable (by simpa [hcsGateVal, fullMask] using maskAv)
    | cons a t =>
      cases t with
      | nil => exact gateOfAvailable (by simpa [hcsGateVal] using toNatAvailable bank a)
      | cons b t =>
        cases t with
        | nil =>
          exact Or.inr ⟨_, _, toNatAvailable bank a, toNatAvailable bank b,
            Or.inl (by simp [hcsGateVal, BitVec.toNat_and])⟩
        | cons c t => simp at hlen
  · cases ins with
    | nil => exact gateOfAvailable (by simpa [hcsGateVal] using zeroAv)
    | cons a t =>
      cases t with
      | nil => exact gateOfAvailable (by simpa [hcsGateVal] using toNatAvailable bank a)
      | cons b t =>
        cases t with
        | nil =>
          exact Or.inr ⟨_, _, toNatAvailable bank a, toNatAvailable bank b,
            Or.inr (by simp [hcsGateVal, BitVec.toNat_or])⟩
        | cons c t => simp at hlen
  · cases ins with
    | nil => exact Or.inl ⟨0, zeroAv, by simpa [hcsGateVal] using notNat (0 : BitVec rows)⟩
    | cons a _ => exact Or.inl ⟨_, toNatAvailable bank a, by simpa [hcsGateVal] using notNat (bank.getD a 0)⟩

theorem hcsBuilds {rows : Nat} (bank : List (BitVec rows))
    (gs : List PEqualNP.CircuitLowerBounds.Gate)
    (hfan : ∀ g ∈ gs, g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or,
      PEqualNP.CircuitLowerBounds.GateOp.not} : Set PEqualNP.CircuitLowerBounds.GateOp) ∧
      g.inputs.length ≤ 2) :
    ∃ vs, vs.length = gs.length ∧ WordBuilds (fullMask rows) (bank.map BitVec.toNat) vs ∧
      ∀ v ∈ gs.foldl hcsStep bank, v.toNat ∈ vs ++ bank.map BitVec.toNat := by
  induction gs generalizing bank with
  | nil => exact ⟨[], rfl, trivial, fun _ h => List.mem_map_of_mem h⟩
  | cons g gs ih =>
    let v := hcsGateVal bank g
    have hg := hfan g List.mem_cons_self
    obtain ⟨xs, len, build, sub⟩ := ih (hcsStep bank g) (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg'))
    have eq : (hcsStep bank g).map BitVec.toNat = bank.map BitVec.toNat ++ [v.toNat] := by
      simp [hcsStep, v]
    rw [eq] at build
    refine ⟨v.toNat :: xs, by simp [len], ⟨hcsGateWord bank g hg.1 hg.2, buildsWeaken ?_ build⟩, ?_⟩
    · intro u hu; exact Or.inr (Or.inr (by simpa [or_comm] using hu))
    · intro u hu; have m := sub u hu; rw [eq] at m
      simpa [List.mem_append, or_assoc, or_left_comm, or_comm] using m

def hcsCheckPow (p : Nat → Bool) : Nat → Nat → Bool
  | 0, s => p s
  | k + 1, s => hcsCheckPow p k s && hcsCheckPow p k (s + 2 ^ k)

theorem hcsCheckPow_spec {p : Nat → Bool} {k s i : Nat}
    (h : hcsCheckPow p k s = true) (lo : s ≤ i) (hi : i < s + 2 ^ k) : p i = true := by
  induction k generalizing s with
  | zero =>
    have e : i = s := by omega
    simpa [hcsCheckPow, e] using h
  | succ k ih =>
    simp only [hcsCheckPow, Bool.and_eq_true] at h
    by_cases hlt : i < s + 2 ^ k
    · exact ih h.1 lo hlt
    · exact ih h.2 (by omega) (by rw [Nat.pow_succ] at hi; omega)

theorem hcsLowerEq {m1 m2 g1 g2 min : Nat} {b1 b2 : List Nat}
    (hm : m1 = m2) (hb : b1 = b2) (hg : g1 = g2)
    (h : Lower m1 b1 g1 min) : Lower m2 b2 g2 min := by
  subst hm; subst hb; subst hg; exact h

theorem hcsEvalWord {n : Nat} (raw : List (BitVec (2 ^ n))) (goal : BitVec (2 ^ n))
    (f : (Fin n → Bool) → Bool)
    (hRaw : hcsCheckPow (fun r => (raw.map fun v => v.getLsbD r) == List.ofFn fun j : Fin n => r.testBit j.val) n 0 = true)
    (hGoal : hcsCheckPow (fun r => goal.getLsbD r == f (fun j : Fin n => r.testBit j.val)) n 0 = true)
    (C : PEqualNP.CircuitLowerBounds.Circuit)
    (hfan : PEqualNP.MetaComplexity.FanInTwo C)
    (hev : ∀ x, C.eval (List.ofFn x) = f x) :
    (C.gates.foldl hcsStep raw).getD C.output 0 = goal := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  let y : Fin n → Bool := fun k => j.testBit k.val
  have hbank : raw.map (fun v => v.getLsbD j) = List.ofFn y :=
    beq_iff_eq.mp (hcsCheckPow_spec hRaw (Nat.zero_le j) (Nat.zero_add _ ▸ hj))
  have hfg : goal.getLsbD j = f y :=
    beq_iff_eq.mp (hcsCheckPow_spec hGoal (Nat.zero_le j) (Nat.zero_add _ ▸ hj))
  have hbits := hcsFoldBits raw ⟨j, hj⟩ C.gates hfan
  have hevj : (C.wires (List.ofFn y)).getD C.output false = f y := hev y
  change (C.gates.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun k => w.getD k false)])
    (List.ofFn y)).getD C.output false = f y at hevj
  rw [← hbank, ← hbits] at hevj
  rw [hfg, ← hevj, ← hcsGetDBit]

theorem hcsLower {n : Nat} (raw : List (BitVec (2 ^ n))) (goal : BitVec (2 ^ n)) (min : Nat)
    (f : (Fin n → Bool) → Bool)
    (hRaw : hcsCheckPow (fun r => (raw.map fun v => v.getLsbD r) == List.ofFn fun j : Fin n => r.testBit j.val) n 0 = true)
    (hGoal : hcsCheckPow (fun r => goal.getLsbD r == f (fun j : Fin n => r.testBit j.val)) n 0 = true)
    (claim : Lower (fullMask (2 ^ n)) (raw.map BitVec.toNat) goal.toNat min)
    (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize n f t) : min ≤ t := by
  obtain ⟨C, hfan, hsz, hev⟩ := h
  obtain ⟨vs, len, built, sub⟩ := hcsBuilds raw C.gates hfan
  let eb := C.gates.foldl hcsStep raw
  have same : eb.getD C.output 0 = goal := hcsEvalWord raw goal f hRaw hGoal C hfan hev
  have av : AvailableWord (fullMask (2 ^ n)) (vs ++ raw.map BitVec.toNat) goal.toNat := by
    rw [← same, List.getD_eq_getElem?_getD]
    cases h : eb[C.output]? with
    | none => exact Or.inl rfl
    | some v => exact Or.inr (Or.inr (sub v (List.mem_of_getElem? h)))
  have lb := claim vs built av
  have hs : C.gates.length ≤ t := hsz
  omega

def moveStage0 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0xf0f0f0f00f0f0f0f, 0), (0xf0f0f0f0, 28)], [(0xf0f0f0f00000000, 28)])
def moveStage1 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0xff00ff0000ff00ff, 0), (0xff00ff00, 24)], [(0xff00ff00000000, 24)])
def moveStage2 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0xffff00000000ffff, 0), (0xffff0000, 16)], [(0xffff00000000, 16)])
def moveStage3 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0x5555555555555555, 1)], [(0xaaaaaaaaaaaaaaaa, 1)])
def moveStage4 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0x3333333333333333, 2)], [(0xcccccccccccccccc, 2)])
def moveStage5 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0xf0f0f0f0f0f0f0f, 4)], [(0xf0f0f0f0f0f0f0f0, 4)])
def moveStage6 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0xc3c3c3c3c3c3c3c3, 0), (0xc0c0c0c0c0c0c0c, 2)], [(0x3030303030303030, 2)])
def moveStage7 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0xcc33cc33cc33cc33, 0), (0xcc00cc00cc00cc, 6)], [(0x3300330033003300, 6)])
def moveStage8 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0xcccc3333cccc3333, 0), (0xcccc0000cccc, 14)], [(0x3333000033330000, 14)])
def moveStage9 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0xff0000ffff0000ff, 0), (0xff000000ff00, 8)], [(0xff000000ff0000, 8)])
def moveStage10 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0xaa55aa55aa55aa55, 0), (0xaa00aa00aa00aa, 7)], [(0x5500550055005500, 7)])
def moveStage11 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0xa5a5a5a5a5a5a5a5, 0), (0xa0a0a0a0a0a0a0a, 3)], [(0x5050505050505050, 3)])
def moveStage12 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0xf0f00f0ff0f00f0f, 0), (0xf0f00000f0f0, 12)], [(0xf0f00000f0f0000, 12)])
def moveStage13 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0xf00ff00ff00ff00f, 0), (0xf000f000f000f0, 4)], [(0xf000f000f000f00, 4)])
def moveStage14 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0x9999999999999999, 0), (0x2222222222222222, 1)], [(0x4444444444444444, 1)])
def moveStage15 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0xcccccccc33333333, 0), (0xcccccccc, 30)], [(0x3333333300000000, 30)])
def moveStage16 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0xff00ff00ff00ff, 8)], [(0xff00ff00ff00ff00, 8)])
def moveStage17 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0xffffffff, 32)], [(0xffffffff00000000, 32)])
def moveStage18 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0xaaaa5555aaaa5555, 0), (0xaaaa0000aaaa, 15)], [(0x5555000055550000, 15)])
def moveStages : Array (List (Nat × Nat) × List (Nat × Nat)) := #[moveStage0, moveStage1, moveStage2, moveStage3, moveStage4, moveStage5, moveStage6, moveStage7, moveStage8, moveStage9, moveStage10, moveStage11, moveStage12, moveStage13, moveStage14, moveStage15, moveStage16, moveStage17, moveStage18]
def sBase : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
def sGoal : Nat := 0xfeeaeaa8eee8e8a8
def s0Mask : Nat := 0x202020202020202
abbrev s0Goal : Nat := sGoal &&& s0Mask
abbrev s0StockWords : List Nat := projectDAGStock s0Mask sBase [3, 4, 5]
def s0Fact : (Nat × List Nat × Nat × Nat) := (s0Mask, s0StockWords, 4, s0Goal)
def s0Cuts : List (Nat × List Nat × Nat × Nat) := []
def s0Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[25, 41, 49, 25, 25, 25, 25, 25, 25, 25, 25, 25, 9, 17, 33, 9, 9, 9, 9, 9, 9, 9, 9, 9], rfl⟩
def s0Sample : (Nat × Nat) := (0x108c42231108a41229088641219, 6)
def s0Witnesses := unpackWitnesses s0StockWords [21025, 287265, 549393]
def s0Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0x1 0x7 2 1 3 1 1 1
def s0Data : (Nat → Nat × Nat) := fun i => decodeNode 1 4 0xe i
def s0Tags := dagTraceTags s0Mask 6 (dagTagBases s0StockWords 0x3cccf 0x28485 6) 3 s0Data
def s0States := dagTrace s0Mask s0StockWords 3 s0Data
def s0MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 64 → Fin 64) × (Fin 64 → Fin 64))) := []
def s0Moves := dagMoves s0MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Autos : DagMovesOK s0Mask s0Goal 64 s0Moves := dagMovesOfCheck (by decide +kernel)
def s0Check := dagCheckNode s0Mask s0Goal s0Chart (dagKnownCloses s0Goal s0Cuts) 1 s0States s0Moves s0Links s0Sample s0Tags
def s0RootAt (token : Nat) : Bool :=
  let s := rootState s0StockWords 3 token
  !dagAllowedRoot s0Witnesses s.2.1 || dagLocal s0Mask s0Goal s0Chart (dagKnownCloses s0Goal s0Cuts) s ||
  dagRef 1 s0States s0Moves s0Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0RootBlock0 : treeBlock 0 8 s0RootAt = true := by decide +kernel
theorem s0Roots : dagCheckRoots s0Mask s0Goal s0Chart (dagKnownCloses s0Goal s0Cuts) s0Witnesses (dagRef 1 s0States s0Moves s0Links 0) s0StockWords 3 = true := s0RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block0 : treeBlock 0 1 s0Check = true := by decide +kernel
theorem s0Blocks : treeBlock 0 1 s0Check = true := s0Block0
theorem s0Known : Known s0Cuts := show Known [] from fun _ h => False.elim (List.not_mem_nil h)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Stock : Lower s0Mask s0StockWords s0Goal 4 := by
  apply lowerDag _ _ _ _ s0Autos _ _ _ s0Known _ s0Roots s0Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s0StockWords; decide +kernel
  · decide +kernel
  · simp only [s0Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    exact False.elim h
def s1Mask : Nat := 0x4444444400000000
abbrev s1Goal : Nat := sGoal &&& s1Mask
abbrev s1StockWords : List Nat := projectDAGStock s1Mask sBase [2, 3, 4]
def s1Fact : (Nat × List Nat × Nat × Nat) := (s1Mask, s1StockWords, 4, s1Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Stock : Lower s1Mask s1StockWords s1Goal 4 := dagShiftLower (width := 64) (moveSchedule moveStages [0, 1, 2, 3, 4, 5]) s0Stock (by decide +kernel)
def s2Mask : Nat := 0x5050505000000000
abbrev s2Goal : Nat := sGoal &&& s2Mask
abbrev s2StockWords : List Nat := projectDAGStock s2Mask sBase [1, 3, 4]
def s2Fact : (Nat × List Nat × Nat × Nat) := (s2Mask, s2StockWords, 4, s2Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Stock : Lower s2Mask s2StockWords s2Goal 4 := dagShiftLower (width := 64) (moveSchedule moveStages [6, 0, 1, 2, 3, 4, 5]) s0Stock (by decide +kernel)
def s3Mask : Nat := 0x5500550000000000
abbrev s3Goal : Nat := sGoal &&& s3Mask
abbrev s3StockWords : List Nat := projectDAGStock s3Mask sBase [1, 2, 4]
def s3Fact : (Nat × List Nat × Nat × Nat) := (s3Mask, s3StockWords, 4, s3Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Stock : Lower s3Mask s3StockWords s3Goal 4 := dagShiftLower (width := 64) (moveSchedule moveStages [7, 0, 2, 3, 4, 5]) s0Stock (by decide +kernel)
def s4Mask : Nat := 0x5555000000000000
abbrev s4Goal : Nat := sGoal &&& s4Mask
abbrev s4StockWords : List Nat := projectDAGStock s4Mask sBase [1, 2, 3]
def s4Fact : (Nat × List Nat × Nat × Nat) := (s4Mask, s4StockWords, 4, s4Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Stock : Lower s4Mask s4StockWords s4Goal 4 := dagShiftLower (width := 64) (moveSchedule moveStages [8, 0, 9, 2, 3, 4, 5]) s0Stock (by decide +kernel)
def s5Mask : Nat := 0xff00
abbrev s5Goal : Nat := sGoal &&& s5Mask
abbrev s5StockWords : List Nat := projectDAGStock s5Mask sBase [0, 1, 2]
def s5Fact : (Nat × List Nat × Nat × Nat) := (s5Mask, s5StockWords, 4, s5Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s5Stock : Lower s5Mask s5StockWords s5Goal 4 := dagShiftLower (width := 64) (moveSchedule moveStages [10, 8, 0]) s0Stock (by decide +kernel)
def s6Mask : Nat := 0xf000f00
abbrev s6Goal : Nat := sGoal &&& s6Mask
abbrev s6StockWords : List Nat := projectDAGStock s6Mask sBase [0, 1, 4]
def s6Fact : (Nat × List Nat × Nat × Nat) := (s6Mask, s6StockWords, 4, s6Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Stock : Lower s6Mask s6StockWords s6Goal 4 := dagShiftLower (width := 64) (moveSchedule moveStages [11, 7, 0, 1, 2, 3, 4]) s0Stock (by decide +kernel)
def s7Mask : Nat := 0xf0f0000
abbrev s7Goal : Nat := sGoal &&& s7Mask
abbrev s7StockWords : List Nat := projectDAGStock s7Mask sBase [0, 1, 3]
def s7Fact : (Nat × List Nat × Nat × Nat) := (s7Mask, s7StockWords, 4, s7Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s7Stock : Lower s7Mask s7StockWords s7Goal 4 := dagShiftLower (width := 64) (moveSchedule moveStages [11, 8, 0, 1, 3, 4]) s0Stock (by decide +kernel)
def s8Mask : Nat := 0x44444444
abbrev s8Goal : Nat := sGoal &&& s8Mask
abbrev s8StockWords : List Nat := projectDAGStock s8Mask sBase [2, 3, 4]
def s8Fact : (Nat × List Nat × Nat × Nat) := (s8Mask, s8StockWords, 4, s8Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s8Stock : Lower s8Mask s8StockWords s8Goal 4 := dagShiftLower (width := 64) (moveSchedule moveStages [0, 1, 2, 3, 4]) s0Stock (by decide +kernel)
def s9Mask : Nat := 0xff0000
abbrev s9Goal : Nat := sGoal &&& s9Mask
abbrev s9StockWords : List Nat := projectDAGStock s9Mask sBase [0, 1, 2]
def s9Fact : (Nat × List Nat × Nat × Nat) := (s9Mask, s9StockWords, 4, s9Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Stock : Lower s9Mask s9StockWords s9Goal 4 := dagShiftLower (width := 64) (moveSchedule moveStages [10, 8, 0, 3, 4]) s0Stock (by decide +kernel)
def s10Mask : Nat := 0x3300330033003300
abbrev s10Goal : Nat := sGoal &&& s10Mask
abbrev s10StockWords : List Nat := projectDAGStock s10Mask sBase [0, 2, 4, 5]
def s10Fact : (Nat × List Nat × Nat × Nat) := (s10Mask, s10StockWords, 6, s10Goal)
def s10Cuts : List (Nat × List Nat × Nat × Nat) := []
def s10Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[13, 25, 41, 60, 13, 13, 13, 13, 13, 13, 13, 13, 28, 44, 56, 9, 28, 28, 28, 28, 28, 28, 28, 28], rfl⟩
def s10Sample : (Nat × Nat) := (0x1c0f0583c0e0f07039048a4121906034120d, 8)
def s10Witnesses := unpackWitnesses s10StockWords [29240, 292920, 555052, 817180]
def s10Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0x301 0xa92c662023141008000f 6 3 12 2 2 3
def s10Data : (Nat → Nat × Nat) := fun i => decodeNode 2 12 0xc5102103c i
def s10Tags := dagTraceTags s10Mask 8 (dagTagBases s10StockWords 0xf8f4e31f 0xd0b0620d 8) 5 s10Data
def s10States := dagTrace s10Mask s10StockWords 5 s10Data
def s10Move0Map (i : Fin 64) : Fin 64 := Fin.ofNat 64 (permuteAxes [0, 1, 4, 3, 2, 5] 0 i.val)
def s10Move0Inverse (i : Fin 64) : Fin 64 := Fin.ofNat 64 (permuteAxes [0, 1, 4, 3, 2, 5] 0 i.val)
def s10Move1Map (i : Fin 64) : Fin 64 := Fin.ofNat 64 (permuteAxes [0, 1, 5, 3, 2, 4] 0 i.val)
def s10Move1Inverse (i : Fin 64) : Fin 64 := Fin.ofNat 64 (permuteAxes [0, 1, 4, 3, 5, 2] 0 i.val)
def s10MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 64 → Fin 64) × (Fin 64 → Fin 64))) := [((moveSchedule moveStages [12]), s10Move0Map, s10Move0Inverse), ((moveSchedule moveStages [0, 2]), s10Move1Map, s10Move1Inverse)]
def s10Moves := dagMoves s10MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Autos : DagMovesOK s10Mask s10Goal 64 s10Moves := dagMovesOfCheck (by decide +kernel)
def s10Check := dagCheckNode s10Mask s10Goal s10Chart (dagKnownCloses s10Goal s10Cuts) 3 s10States s10Moves s10Links s10Sample s10Tags
def s10RootAt (token : Nat) : Bool :=
  let s := rootState s10StockWords 5 token
  !dagAllowedRoot s10Witnesses s.2.1 || dagLocal s10Mask s10Goal s10Chart (dagKnownCloses s10Goal s10Cuts) s ||
  dagRef 3 s10States s10Moves s10Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10RootBlock0 : treeBlock 0 16 s10RootAt = true := by decide +kernel
theorem s10Roots : dagCheckRoots s10Mask s10Goal s10Chart (dagKnownCloses s10Goal s10Cuts) s10Witnesses (dagRef 3 s10States s10Moves s10Links 0) s10StockWords 5 = true := s10RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block0 : treeBlock 0 3 s10Check = true := by decide +kernel
theorem s10Blocks : treeBlock 0 3 s10Check = true := s10Block0
theorem s10Known : Known s10Cuts := show Known [] from fun _ h => False.elim (List.not_mem_nil h)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Stock : Lower s10Mask s10StockWords s10Goal 6 := by
  apply lowerDag _ _ _ _ s10Autos _ _ _ s10Known _ s10Roots s10Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s10StockWords; decide +kernel
  · decide +kernel
  · simp only [s10Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    exact False.elim h
def s11Mask : Nat := 0x303030303030303
abbrev s11Goal : Nat := sGoal &&& s11Mask
abbrev s11StockWords : List Nat := projectDAGStock s11Mask sBase [0, 3, 4, 5]
def s11Fact : (Nat × List Nat × Nat × Nat) := (s11Mask, s11StockWords, 5, s11Goal)
def s11Witnesses := unpackWitnesses s11StockWords [29240, 283169, 549409, 811537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11Stock : Lower s11Mask s11StockWords s11Goal 5 := by
  apply essentialLift (witnesses := s11Witnesses) (cut := s0Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s0StockWords) (by decide +kernel)
  · exact s0Stock
  · decide +kernel
def s12Mask : Nat := 0x2222222222222222
abbrev s12Goal : Nat := sGoal &&& s12Mask
abbrev s12StockWords : List Nat := projectDAGStock s12Mask sBase [2, 3, 4, 5]
def s12Fact : (Nat × List Nat × Nat × Nat) := (s12Mask, s12StockWords, 5, s12Goal)
def s12Witnesses := unpackWitnesses s12StockWords [18977, 283169, 549409, 811537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12Stock : Lower s12Mask s12StockWords s12Goal 5 := by
  apply essentialLift (witnesses := s12Witnesses) (cut := s0Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s0StockWords) (by decide +kernel)
  · exact s0Stock
  · decide +kernel
def s13Mask : Nat := 0x5555555500000000
abbrev s13Goal : Nat := sGoal &&& s13Mask
abbrev s13StockWords : List Nat := projectDAGStock s13Mask sBase [1, 2, 3, 4]
def s13Fact : (Nat × List Nat × Nat × Nat) := (s13Mask, s13StockWords, 7, s13Goal)
def s13Cuts : List (Nat × List Nat × Nat × Nat) := [s1Fact, s2Fact, s3Fact, s4Fact]
def s13Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[46, 54, 58, 60, 46, 46, 46, 46, 46, 46, 46, 46, 38, 42, 44, 50, 52, 56, 38, 38, 38, 38, 38, 38], rfl⟩
def s13Sample : (Nat × Nat) := (0x1c0f0683c160f0703a190e8543a1a0d86436130d8582e150b84c2e, 12)
def s13Witnesses := unpackWitnesses s13StockWords [29752, 292920, 555060, 817196]
def s13Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0x242e4002cc3401 0x15892a3191c6269866410c9894960a62004629064b1db13b16205664e8cc6cc98a13027160360c03c08040000f 9 4 12 3 4 4
def s13Data : (Nat → Nat × Nat) := fun i => decodeNode 3 14 0xc49593401e58a20104078 i
def s13Tags := dagTraceTags s13Mask 12 (dagTagBases s13StockWords 0xff8fc7e3f1ff 0xdb0b4662d0db 12) 6 s13Data
def s13States := dagTrace s13Mask s13StockWords 6 s13Data
def s13Move0Map (i : Fin 64) : Fin 64 := Fin.ofNat 64 (permuteAxes [0, 1, 3, 2, 4, 5] 0 i.val)
def s13Move0Inverse (i : Fin 64) : Fin 64 := Fin.ofNat 64 (permuteAxes [0, 1, 3, 2, 4, 5] 0 i.val)
def s13Move1Map (i : Fin 64) : Fin 64 := Fin.ofNat 64 (permuteAxes [0, 1, 4, 2, 3, 5] 0 i.val)
def s13Move1Inverse (i : Fin 64) : Fin 64 := Fin.ofNat 64 (permuteAxes [0, 1, 3, 4, 2, 5] 0 i.val)
def s13Move2Map (i : Fin 64) : Fin 64 := Fin.ofNat 64 (permuteAxes [0, 2, 1, 3, 4, 5] 0 i.val)
def s13Move2Inverse (i : Fin 64) : Fin 64 := Fin.ofNat 64 (permuteAxes [0, 2, 1, 3, 4, 5] 0 i.val)
def s13Move3Map (i : Fin 64) : Fin 64 := Fin.ofNat 64 (permuteAxes [0, 2, 3, 1, 4, 5] 0 i.val)
def s13Move3Inverse (i : Fin 64) : Fin 64 := Fin.ofNat 64 (permuteAxes [0, 3, 1, 2, 4, 5] 0 i.val)
def s13Move4Map (i : Fin 64) : Fin 64 := Fin.ofNat 64 (permuteAxes [0, 2, 4, 1, 3, 5] 0 i.val)
def s13Move4Inverse (i : Fin 64) : Fin 64 := Fin.ofNat 64 (permuteAxes [0, 3, 1, 4, 2, 5] 0 i.val)
def s13Move5Map (i : Fin 64) : Fin 64 := Fin.ofNat 64 (permuteAxes [0, 3, 1, 2, 4, 5] 0 i.val)
def s13Move5Inverse (i : Fin 64) : Fin 64 := Fin.ofNat 64 (permuteAxes [0, 2, 3, 1, 4, 5] 0 i.val)
def s13Move6Map (i : Fin 64) : Fin 64 := Fin.ofNat 64 (permuteAxes [0, 3, 4, 1, 2, 5] 0 i.val)
def s13Move6Inverse (i : Fin 64) : Fin 64 := Fin.ofNat 64 (permuteAxes [0, 3, 4, 1, 2, 5] 0 i.val)
def s13Move7Map (i : Fin 64) : Fin 64 := Fin.ofNat 64 (permuteAxes [0, 4, 1, 2, 3, 5] 0 i.val)
def s13Move7Inverse (i : Fin 64) : Fin 64 := Fin.ofNat 64 (permuteAxes [0, 2, 3, 4, 1, 5] 0 i.val)
def s13Move8Map (i : Fin 64) : Fin 64 := Fin.ofNat 64 (permuteAxes [0, 1, 2, 4, 3, 5] 0 i.val)
def s13Move8Inverse (i : Fin 64) : Fin 64 := Fin.ofNat 64 (permuteAxes [0, 1, 2, 4, 3, 5] 0 i.val)
def s13Move9Map (i : Fin 64) : Fin 64 := Fin.ofNat 64 (permuteAxes [0, 2, 1, 4, 3, 5] 0 i.val)
def s13Move9Inverse (i : Fin 64) : Fin 64 := Fin.ofNat 64 (permuteAxes [0, 2, 1, 4, 3, 5] 0 i.val)
def s13MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 64 → Fin 64) × (Fin 64 → Fin 64))) := [((moveSchedule moveStages [13]), s13Move0Map, s13Move0Inverse), ((moveSchedule moveStages [12, 9]), s13Move1Map, s13Move1Inverse), ((moveSchedule moveStages [6]), s13Move2Map, s13Move2Inverse), ((moveSchedule moveStages [6, 13]), s13Move3Map, s13Move3Inverse), ((moveSchedule moveStages [6, 12, 9]), s13Move4Map, s13Move4Inverse), ((moveSchedule moveStages [7, 13]), s13Move5Map, s13Move5Inverse), ((moveSchedule moveStages [7, 12]), s13Move6Map, s13Move6Inverse), ((moveSchedule moveStages [8, 12, 9]), s13Move7Map, s13Move7Inverse), ((moveSchedule moveStages [9]), s13Move8Map, s13Move8Inverse), ((moveSchedule moveStages [6, 9]), s13Move9Map, s13Move9Inverse)]
def s13Moves := dagMoves s13MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Autos : DagMovesOK s13Mask s13Goal 64 s13Moves := dagMovesOfCheck (by decide +kernel)
def s13Check := dagCheckNode s13Mask s13Goal s13Chart (dagKnownCloses s13Goal s13Cuts) 6 s13States s13Moves s13Links s13Sample s13Tags
def s13RootAt (token : Nat) : Bool :=
  let s := rootState s13StockWords 6 token
  !dagAllowedRoot s13Witnesses s.2.1 || dagLocal s13Mask s13Goal s13Chart (dagKnownCloses s13Goal s13Cuts) s ||
  dagRef 6 s13States s13Moves s13Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13RootBlock0 : treeBlock 0 16 s13RootAt = true := by decide +kernel
theorem s13Roots : dagCheckRoots s13Mask s13Goal s13Chart (dagKnownCloses s13Goal s13Cuts) s13Witnesses (dagRef 6 s13States s13Moves s13Links 0) s13StockWords 6 = true := s13RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block0 : treeBlock 0 6 s13Check = true := by decide +kernel
theorem s13Blocks : treeBlock 0 6 s13Check = true := s13Block0
theorem s13Known : Known s13Cuts := extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s4Stock) s3Stock) s2Stock) s1Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Stock : Lower s13Mask s13StockWords s13Goal 7 := by
  apply lowerDag _ _ _ _ s13Autos _ _ _ s13Known _ s13Roots s13Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s13StockWords; decide +kernel
  · decide +kernel
  · simp only [s13Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl <;> decide +kernel
def s14Mask : Nat := 0xffff
abbrev s14Goal : Nat := sGoal &&& s14Mask
abbrev s14StockWords : List Nat := projectDAGStock s14Mask sBase [0, 1, 2, 3]
def s14Fact : (Nat × List Nat × Nat × Nat) := (s14Mask, s14StockWords, 5, s14Goal)
def s14Witnesses := unpackWitnesses s14StockWords [6668, 269324, 531466, 793606]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Stock : Lower s14Mask s14StockWords s14Goal 5 := by
  apply essentialLift (witnesses := s14Witnesses) (cut := s5Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s5StockWords) (by decide +kernel)
  · exact s5Stock
  · decide +kernel
def s15Mask : Nat := 0xf0f0f0f
abbrev s15Goal : Nat := sGoal &&& s15Mask
abbrev s15StockWords : List Nat := projectDAGStock s15Mask sBase [0, 1, 3, 4]
def s15Fact : (Nat × List Nat × Nat × Nat) := (s15Mask, s15StockWords, 5, s15Goal)
def s15Witnesses := unpackWitnesses s15StockWords [12824, 275480, 537618, 799754]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Stock : Lower s15Mask s15StockWords s15Goal 5 := by
  apply essentialLift (witnesses := s15Witnesses) (cut := s6Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s6StockWords) (by decide +kernel)
  · exact s6Stock
  · decide +kernel
def s16Mask : Nat := 0xff00ff00
abbrev s16Goal : Nat := sGoal &&& s16Mask
abbrev s16StockWords : List Nat := projectDAGStock s16Mask sBase [0, 1, 2, 4]
def s16Fact : (Nat × List Nat × Nat × Nat) := (s16Mask, s16StockWords, 5, s16Goal)
def s16Witnesses := unpackWitnesses s16StockWords [14876, 277532, 531466, 799754]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Stock : Lower s16Mask s16StockWords s16Goal 5 := by
  apply essentialLift (witnesses := s16Witnesses) (cut := s5Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s5StockWords) (by decide +kernel)
  · exact s5Stock
  · decide +kernel
def s17Mask : Nat := 0xf000f000f000f00
abbrev s17Goal : Nat := sGoal &&& s17Mask
abbrev s17StockWords : List Nat := projectDAGStock s17Mask sBase [0, 1, 4, 5]
def s17Fact : (Nat × List Nat × Nat × Nat) := (s17Mask, s17StockWords, 5, s17Goal)
def s17Witnesses := unpackWitnesses s17StockWords [29240, 291896, 554026, 807433]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s17Stock : Lower s17Mask s17StockWords s17Goal 5 := by
  apply essentialLift (witnesses := s17Witnesses) (cut := s6Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s6StockWords) (by decide +kernel)
  · exact s6Stock
  · decide +kernel
def s18Mask : Nat := 0x3333000033330000
abbrev s18Goal : Nat := sGoal &&& s18Mask
abbrev s18StockWords : List Nat := projectDAGStock s18Mask sBase [0, 2, 3, 5]
def s18Fact : (Nat × List Nat × Nat × Nat) := (s18Mask, s18StockWords, 6, s18Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Stock : Lower s18Mask s18StockWords s18Goal 6 := dagShiftLower (width := 64) (moveSchedule moveStages [9]) s10Stock (by decide +kernel)
def s19Mask : Nat := 0x3333333300000000
abbrev s19Goal : Nat := sGoal &&& s19Mask
abbrev s19StockWords : List Nat := projectDAGStock s19Mask sBase [0, 2, 3, 4]
def s19Fact : (Nat × List Nat × Nat × Nat) := (s19Mask, s19StockWords, 6, s19Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s19Stock : Lower s19Mask s19StockWords s19Goal 6 := dagShiftLower (width := 64) (moveSchedule moveStages [1, 2]) s10Stock (by decide +kernel)
def s20Mask : Nat := 0xffff00000000
abbrev s20Goal : Nat := sGoal &&& s20Mask
abbrev s20StockWords : List Nat := projectDAGStock s20Mask sBase [0, 1, 2, 3]
def s20Fact : (Nat × List Nat × Nat × Nat) := (s20Mask, s20StockWords, 6, s20Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20Stock : Lower s20Mask s20StockWords s20Goal 6 := dagShiftLower (width := 64) (moveSchedule moveStages [8, 12, 1]) s10Stock (by decide +kernel)
def s21Mask : Nat := 0xff00ff00000000
abbrev s21Goal : Nat := sGoal &&& s21Mask
abbrev s21StockWords : List Nat := projectDAGStock s21Mask sBase [0, 1, 2, 4]
def s21Fact : (Nat × List Nat × Nat × Nat) := (s21Mask, s21StockWords, 6, s21Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s21Stock : Lower s21Mask s21StockWords s21Goal 6 := dagShiftLower (width := 64) (moveSchedule moveStages [7, 13, 1, 2]) s10Stock (by decide +kernel)
def s22Mask : Nat := 0xf0f0f0f00000000
abbrev s22Goal : Nat := sGoal &&& s22Mask
abbrev s22StockWords : List Nat := projectDAGStock s22Mask sBase [0, 1, 3, 4]
def s22Fact : (Nat × List Nat × Nat × Nat) := (s22Mask, s22StockWords, 6, s22Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Stock : Lower s22Mask s22StockWords s22Goal 6 := dagShiftLower (width := 64) (moveSchedule moveStages [6, 1, 2]) s10Stock (by decide +kernel)
def s23Mask : Nat := 0xcccccccc00000000
abbrev s23Goal : Nat := sGoal &&& s23Mask
abbrev s23StockWords : List Nat := projectDAGStock s23Mask sBase [0, 2, 3, 4]
def s23Fact : (Nat × List Nat × Nat × Nat) := (s23Mask, s23StockWords, 5, s23Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s23Stock : Lower s23Mask s23StockWords s23Goal 5 := dagShiftLower (width := 64) (moveSchedule moveStages [14, 15, 0, 1, 2, 4]) s12Stock (by decide +kernel)
def s24Mask : Nat := 0xff00ff
abbrev s24Goal : Nat := sGoal &&& s24Mask
abbrev s24StockWords : List Nat := projectDAGStock s24Mask sBase [0, 1, 2, 4]
def s24Fact : (Nat × List Nat × Nat × Nat) := (s24Mask, s24StockWords, 5, s24Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24Stock : Lower s24Mask s24StockWords s24Goal 5 := dagShiftLower (width := 64) (moveSchedule moveStages [9]) s14Stock (by decide +kernel)
def s25Mask : Nat := 0x55555555
abbrev s25Goal : Nat := sGoal &&& s25Mask
abbrev s25StockWords : List Nat := projectDAGStock s25Mask sBase [1, 2, 3, 4]
def s25Fact : (Nat × List Nat × Nat × Nat) := (s25Mask, s25StockWords, 5, s25Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s25Stock : Lower s25Mask s25StockWords s25Goal 5 := dagShiftLower (width := 64) (moveSchedule moveStages [14, 0, 1, 2]) s11Stock (by decide +kernel)
def s26Mask : Nat := 0xcccccccc
abbrev s26Goal : Nat := sGoal &&& s26Mask
abbrev s26StockWords : List Nat := projectDAGStock s26Mask sBase [0, 2, 3, 4]
def s26Fact : (Nat × List Nat × Nat × Nat) := (s26Mask, s26StockWords, 5, s26Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s26Stock : Lower s26Mask s26StockWords s26Goal 5 := dagShiftLower (width := 64) (moveSchedule moveStages [14, 15, 0, 1, 2]) s12Stock (by decide +kernel)
def s27Mask : Nat := 0xffff0000
abbrev s27Goal : Nat := sGoal &&& s27Mask
abbrev s27StockWords : List Nat := projectDAGStock s27Mask sBase [0, 1, 2, 3]
def s27Fact : (Nat × List Nat × Nat × Nat) := (s27Mask, s27StockWords, 5, s27Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27Stock : Lower s27Mask s27StockWords s27Goal 5 := dagShiftLower (width := 64) (moveSchedule moveStages [9]) s16Stock (by decide +kernel)
def s28Mask : Nat := 0xa0a0a0a0a0a0a0a
abbrev s28Goal : Nat := sGoal &&& s28Mask
abbrev s28StockWords : List Nat := projectDAGStock s28Mask sBase [1, 3, 4, 5]
def s28Fact : (Nat × List Nat × Nat × Nat) := (s28Mask, s28StockWords, 5, s28Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s28Stock : Lower s28Mask s28StockWords s28Goal 5 := dagShiftLower (width := 64) (moveSchedule moveStages [6]) s12Stock (by decide +kernel)
def s29Mask : Nat := 0xf0f00000f0f0000
abbrev s29Goal : Nat := sGoal &&& s29Mask
abbrev s29StockWords : List Nat := projectDAGStock s29Mask sBase [0, 1, 3, 5]
def s29Fact : (Nat × List Nat × Nat × Nat) := (s29Mask, s29StockWords, 5, s29Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s29Stock : Lower s29Mask s29StockWords s29Goal 5 := dagShiftLower (width := 64) (moveSchedule moveStages [9]) s17Stock (by decide +kernel)
def s30Mask : Nat := 0xff000000ff00
abbrev s30Goal : Nat := sGoal &&& s30Mask
abbrev s30StockWords : List Nat := projectDAGStock s30Mask sBase [0, 1, 2, 5]
def s30Fact : (Nat × List Nat × Nat × Nat) := (s30Mask, s30StockWords, 5, s30Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s30Stock : Lower s30Mask s30StockWords s30Goal 5 := dagShiftLower (width := 64) (moveSchedule moveStages [13, 9, 5, 16]) s17Stock (by decide +kernel)
def s31Mask : Nat := 0x5500550055005500
abbrev s31Goal : Nat := sGoal &&& s31Mask
abbrev s31StockWords : List Nat := projectDAGStock s31Mask sBase [1, 2, 4, 5]
def s31Fact : (Nat × List Nat × Nat × Nat) := (s31Mask, s31StockWords, 5, s31Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s31Stock : Lower s31Mask s31StockWords s31Goal 5 := dagShiftLower (width := 64) (moveSchedule moveStages [14, 6, 12, 1, 17]) s14Stock (by decide +kernel)
def s32Mask : Nat := 0xff00ff0000000000
abbrev s32Goal : Nat := sGoal &&& s32Mask
abbrev s32StockWords : List Nat := projectDAGStock s32Mask sBase [0, 1, 2, 4]
def s32Fact : (Nat × List Nat × Nat × Nat) := (s32Mask, s32StockWords, 5, s32Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s32Stock : Lower s32Mask s32StockWords s32Goal 5 := dagShiftLower (width := 64) (moveSchedule moveStages [10, 15, 13, 1, 2, 4]) s12Stock (by decide +kernel)
def s33Mask : Nat := 0x5050505050505050
abbrev s33Goal : Nat := sGoal &&& s33Mask
abbrev s33StockWords : List Nat := projectDAGStock s33Mask sBase [1, 3, 4, 5]
def s33Fact : (Nat × List Nat × Nat × Nat) := (s33Mask, s33StockWords, 5, s33Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s33Stock : Lower s33Mask s33StockWords s33Goal 5 := dagShiftLower (width := 64) (moveSchedule moveStages [14, 7, 12, 1, 2, 17]) s14Stock (by decide +kernel)
def s34Mask : Nat := 0xff000000ff0000
abbrev s34Goal : Nat := sGoal &&& s34Mask
abbrev s34StockWords : List Nat := projectDAGStock s34Mask sBase [0, 1, 2, 5]
def s34Fact : (Nat × List Nat × Nat × Nat) := (s34Mask, s34StockWords, 5, s34Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s34Stock : Lower s34Mask s34StockWords s34Goal 5 := dagShiftLower (width := 64) (moveSchedule moveStages [13, 9]) s17Stock (by decide +kernel)
def s35Mask : Nat := 0xf0f0f0f000000000
abbrev s35Goal : Nat := sGoal &&& s35Mask
abbrev s35StockWords : List Nat := projectDAGStock s35Mask sBase [0, 1, 3, 4]
def s35Fact : (Nat × List Nat × Nat × Nat) := (s35Mask, s35StockWords, 5, s35Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s35Stock : Lower s35Mask s35StockWords s35Goal 5 := dagShiftLower (width := 64) (moveSchedule moveStages [11, 15, 1, 2, 4]) s12Stock (by decide +kernel)
def s36Mask : Nat := 0xffff000000000000
abbrev s36Goal : Nat := sGoal &&& s36Mask
abbrev s36StockWords : List Nat := projectDAGStock s36Mask sBase [0, 1, 2, 3]
def s36Fact : (Nat × List Nat × Nat × Nat) := (s36Mask, s36StockWords, 5, s36Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s36Stock : Lower s36Mask s36StockWords s36Goal 5 := dagShiftLower (width := 64) (moveSchedule moveStages [18, 15, 12, 1, 4]) s12Stock (by decide +kernel)
def s37Mask : Nat := 0x3333333333333333
abbrev s37Goal : Nat := sGoal &&& s37Mask
abbrev s37StockWords : List Nat := projectDAGStock s37Mask sBase [0, 2, 3, 4, 5]
def s37Fact : (Nat × List Nat × Nat × Nat) := (s37Mask, s37StockWords, 9, s37Goal)
def s37Cuts : List (Nat × List Nat × Nat × Nat) := [s10Fact, s18Fact, s19Fact, s11Fact, s12Fact, s0Fact]
def s37Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[5, 25, 41, 49, 60, 5, 5, 5, 5, 5, 5, 5, 28, 44, 52, 56, 9, 17, 33, 28, 28, 28, 28, 28], rfl⟩
def s37Sample : (Nat × Nat) := (0x1c0f0683c160f0383c1c0e47031180c44231088c45029108a412291209442250e07438190c064221904864221504834020d048140805, 24)
def s37Witnesses := unpackWitnesses s37StockWords [29240, 292920, 555060, 817196, 1079324]
def s37Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0xf01000000000d8c000000d23b8d000000b23000000a66000000a0300086d00000000000084100000070a6c20000000006635490005214c30000004060000003a3000343267032001 0x2fc3c54fa21bb0f85d27c2d63e16310294cfc5663a1f3142c8188640942c032060081461c07a4b00ac40e7c3814c9989e4b148c666462711310875881346665a3270918f82cc6c1262a04314727a20970fc49870a2f443161c08a4b14207c610321081337b0e03d258036204ee1c47e4ccbb258df6330fb1387588130666583270c18d808c51380665c0270e00d85c071b5e881ac386cc9f0664c830c40083146b01f0580c82a03c140084849e1424c1a18701092c07b1024bd10a58701292c48b1f2398f0a2c644e63008b13039890180208bf4425e1c02e4b113e8849c3804c96220cf8906640832662e1c0164b006c4083c3821c9600d8810987106933224963198cc0cc4e046200118a29b0e2552666692c753198a989c4cc40a33333199388cc6c4062a1b3144981994c09c260360d0130500781c024020100001f 12 5 12 6 3 5
def s37Data : (Nat → Nat × Nat) := fun i => decodeNode 6 18 0xc3cbe4fab63ead882b31dad89c19339f0e2892c9d8801c3f930e2431b064b2102684c541627724b1e6207006dc314070e1493251881401c5c0c9401e50021401b064b0e6263a4b0f6203d890e01304040c92c2c03c192c20c9880090589c292c1588026200cc5020080407c0 i
def s37Tags := dagTraceTags s37Mask 24 (dagTagBases s37StockWords 0xfffc00ff83f0f873ecf00e1f0fffff 0xef6c00de83d0bc53aa700b0101b47e 24) 8 s37Data
def s37States := dagTrace s37Mask s37StockWords 8 s37Data
def s37Move0Map (i : Fin 64) : Fin 64 := Fin.ofNat 64 (permuteAxes [0, 1, 2, 4, 3, 5] 0 i.val)
def s37Move0Inverse (i : Fin 64) : Fin 64 := Fin.ofNat 64 (permuteAxes [0, 1, 2, 4, 3, 5] 0 i.val)
def s37Move1Map (i : Fin 64) : Fin 64 := Fin.ofNat 64 (permuteAxes [0, 1, 2, 5, 3, 4] 0 i.val)
def s37Move1Inverse (i : Fin 64) : Fin 64 := Fin.ofNat 64 (permuteAxes [0, 1, 2, 4, 5, 3] 0 i.val)
def s37Move2Map (i : Fin 64) : Fin 64 := Fin.ofNat 64 (permuteAxes [0, 1, 2, 3, 5, 4] 0 i.val)
def s37Move2Inverse (i : Fin 64) : Fin 64 := Fin.ofNat 64 (permuteAxes [0, 1, 2, 3, 5, 4] 0 i.val)
def s37Move3Map (i : Fin 64) : Fin 64 := Fin.ofNat 64 (permuteAxes [0, 1, 2, 4, 5, 3] 0 i.val)
def s37Move3Inverse (i : Fin 64) : Fin 64 := Fin.ofNat 64 (permuteAxes [0, 1, 2, 5, 3, 4] 0 i.val)
def s37MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 64 → Fin 64) × (Fin 64 → Fin 64))) := [((moveSchedule moveStages [9]), s37Move0Map, s37Move0Inverse), ((moveSchedule moveStages [1, 2]), s37Move1Map, s37Move1Inverse), ((moveSchedule moveStages [2]), s37Move2Map, s37Move2Inverse), ((moveSchedule moveStages [9, 2]), s37Move3Map, s37Move3Inverse)]
def s37Moves := dagMoves s37MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s37Autos : DagMovesOK s37Mask s37Goal 64 s37Moves := dagMovesOfCheck (by decide +kernel)
def s37Check := dagCheckNode s37Mask s37Goal s37Chart (dagKnownCloses s37Goal s37Cuts) 48 s37States s37Moves s37Links s37Sample s37Tags
def s37RootAt (token : Nat) : Bool :=
  let s := rootState s37StockWords 8 token
  !dagAllowedRoot s37Witnesses s.2.1 || dagLocal s37Mask s37Goal s37Chart (dagKnownCloses s37Goal s37Cuts) s ||
  dagRef 48 s37States s37Moves s37Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s37RootBlock0 : treeBlock 0 32 s37RootAt = true := by decide +kernel
theorem s37Roots : dagCheckRoots s37Mask s37Goal s37Chart (dagKnownCloses s37Goal s37Cuts) s37Witnesses (dagRef 48 s37States s37Moves s37Links 0) s37StockWords 8 = true := s37RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s37Block0 : treeBlock 0 16 s37Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s37Block16 : treeBlock 16 16 s37Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s37Block32 : treeBlock 32 16 s37Check = true := by decide +kernel
theorem s37Verified : treeBlock 0 48 s37Check = true := (@treeBlock_merge 0 16 32 s37Check s37Block0 (@treeBlock_merge 16 16 16 s37Check s37Block16 s37Block32))
theorem s37Blocks : treeBlock 0 48 s37Check = true := s37Verified
theorem s37Known : Known s37Cuts := extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s0Stock) s12Stock) s11Stock) s19Stock) s18Stock) s10Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s37Stock : Lower s37Mask s37StockWords s37Goal 9 := by
  apply lowerDag _ _ _ _ s37Autos _ _ _ s37Known _ s37Roots s37Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s37StockWords; decide +kernel
  · decide +kernel
  · simp only [s37Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def s38Mask : Nat := 0xffffffff00000000
abbrev s38Goal : Nat := sGoal &&& s38Mask
abbrev s38StockWords : List Nat := projectDAGStock s38Mask sBase [0, 1, 2, 3, 4]
def s38Fact : (Nat × List Nat × Nat × Nat) := (s38Mask, s38StockWords, 9, s38Goal)
def s38Cuts : List (Nat × List Nat × Nat × Nat) := [s13Fact, s19Fact, s20Fact, s21Fact, s22Fact, s23Fact]
def s38Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[35, 37, 41, 49, 46, 54, 58, 60, 35, 35, 35, 35, 38, 42, 44, 50, 52, 56, 33, 38, 38, 38, 38, 38], rfl⟩
def s38Sample : (Nat × Nat) := (0x683c150e870391a0d86436130d84231160b8542e130b842291209442251108c4223, 15)
def s38Witnesses := unpackWitnesses s38StockWords [29240, 291896, 555064, 817204, 1079340]
def s38Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0x4cc0000892d83401 0x227a206c43698712f0e01c9612c38a926e2a4b2631b8462b04c41070e1ec9bb192c5ac6e958accb10153371a65614c7c098a0001f 9 4 12 3 4 4
def s38Data : (Nat → Nat × Nat) := fun i => decodeNode 3 15 0x18878c7cb15a92c6c408c5080f8 i
def s38Tags := dagTraceTags s38Mask 15 (dagTagBases s38StockWords 0x7f00e1e13bb1771911f 0x5c0061812aa13310115 15) 8 s38Data
def s38States := dagTrace s38Mask s38StockWords 8 s38Data
def s38Move0Map (i : Fin 64) : Fin 64 := Fin.ofNat 64 (permuteAxes [0, 1, 3, 2, 4, 5] 0 i.val)
def s38Move0Inverse (i : Fin 64) : Fin 64 := Fin.ofNat 64 (permuteAxes [0, 1, 3, 2, 4, 5] 0 i.val)
def s38Move1Map (i : Fin 64) : Fin 64 := Fin.ofNat 64 (permuteAxes [0, 1, 4, 2, 3, 5] 0 i.val)
def s38Move1Inverse (i : Fin 64) : Fin 64 := Fin.ofNat 64 (permuteAxes [0, 1, 3, 4, 2, 5] 0 i.val)
def s38Move2Map (i : Fin 64) : Fin 64 := Fin.ofNat 64 (permuteAxes [0, 2, 1, 3, 4, 5] 0 i.val)
def s38Move2Inverse (i : Fin 64) : Fin 64 := Fin.ofNat 64 (permuteAxes [0, 2, 1, 3, 4, 5] 0 i.val)
def s38Move3Map (i : Fin 64) : Fin 64 := Fin.ofNat 64 (permuteAxes [0, 2, 3, 1, 4, 5] 0 i.val)
def s38Move3Inverse (i : Fin 64) : Fin 64 := Fin.ofNat 64 (permuteAxes [0, 3, 1, 2, 4, 5] 0 i.val)
def s38Move4Map (i : Fin 64) : Fin 64 := Fin.ofNat 64 (permuteAxes [0, 2, 4, 1, 3, 5] 0 i.val)
def s38Move4Inverse (i : Fin 64) : Fin 64 := Fin.ofNat 64 (permuteAxes [0, 3, 1, 4, 2, 5] 0 i.val)
def s38Move5Map (i : Fin 64) : Fin 64 := Fin.ofNat 64 (permuteAxes [0, 3, 1, 2, 4, 5] 0 i.val)
def s38Move5Inverse (i : Fin 64) : Fin 64 := Fin.ofNat 64 (permuteAxes [0, 2, 3, 1, 4, 5] 0 i.val)
def s38Move6Map (i : Fin 64) : Fin 64 := Fin.ofNat 64 (permuteAxes [0, 3, 4, 1, 2, 5] 0 i.val)
def s38Move6Inverse (i : Fin 64) : Fin 64 := Fin.ofNat 64 (permuteAxes [0, 3, 4, 1, 2, 5] 0 i.val)
def s38Move7Map (i : Fin 64) : Fin 64 := Fin.ofNat 64 (permuteAxes [0, 4, 1, 2, 3, 5] 0 i.val)
def s38Move7Inverse (i : Fin 64) : Fin 64 := Fin.ofNat 64 (permuteAxes [0, 2, 3, 4, 1, 5] 0 i.val)
def s38Move8Map (i : Fin 64) : Fin 64 := Fin.ofNat 64 (permuteAxes [0, 1, 2, 4, 3, 5] 0 i.val)
def s38Move8Inverse (i : Fin 64) : Fin 64 := Fin.ofNat 64 (permuteAxes [0, 1, 2, 4, 3, 5] 0 i.val)
def s38Move9Map (i : Fin 64) : Fin 64 := Fin.ofNat 64 (permuteAxes [0, 1, 3, 4, 2, 5] 0 i.val)
def s38Move9Inverse (i : Fin 64) : Fin 64 := Fin.ofNat 64 (permuteAxes [0, 1, 4, 2, 3, 5] 0 i.val)
def s38MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 64 → Fin 64) × (Fin 64 → Fin 64))) := [((moveSchedule moveStages [13]), s38Move0Map, s38Move0Inverse), ((moveSchedule moveStages [12, 9]), s38Move1Map, s38Move1Inverse), ((moveSchedule moveStages [6]), s38Move2Map, s38Move2Inverse), ((moveSchedule moveStages [6, 13]), s38Move3Map, s38Move3Inverse), ((moveSchedule moveStages [6, 12, 9]), s38Move4Map, s38Move4Inverse), ((moveSchedule moveStages [7, 13]), s38Move5Map, s38Move5Inverse), ((moveSchedule moveStages [7, 12]), s38Move6Map, s38Move6Inverse), ((moveSchedule moveStages [8, 12, 9]), s38Move7Map, s38Move7Inverse), ((moveSchedule moveStages [9]), s38Move8Map, s38Move8Inverse), ((moveSchedule moveStages [13, 9]), s38Move9Map, s38Move9Inverse)]
def s38Moves := dagMoves s38MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s38Autos : DagMovesOK s38Mask s38Goal 64 s38Moves := dagMovesOfCheck (by decide +kernel)
def s38Check := dagCheckNode s38Mask s38Goal s38Chart (dagKnownCloses s38Goal s38Cuts) 7 s38States s38Moves s38Links s38Sample s38Tags
def s38RootAt (token : Nat) : Bool :=
  let s := rootState s38StockWords 8 token
  !dagAllowedRoot s38Witnesses s.2.1 || dagLocal s38Mask s38Goal s38Chart (dagKnownCloses s38Goal s38Cuts) s ||
  dagRef 7 s38States s38Moves s38Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s38RootBlock0 : treeBlock 0 32 s38RootAt = true := by decide +kernel
theorem s38Roots : dagCheckRoots s38Mask s38Goal s38Chart (dagKnownCloses s38Goal s38Cuts) s38Witnesses (dagRef 7 s38States s38Moves s38Links 0) s38StockWords 8 = true := s38RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s38Block0 : treeBlock 0 7 s38Check = true := by decide +kernel
theorem s38Blocks : treeBlock 0 7 s38Check = true := s38Block0
theorem s38Known : Known s38Cuts := extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s23Stock) s22Stock) s21Stock) s20Stock) s19Stock) s13Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s38Stock : Lower s38Mask s38StockWords s38Goal 9 := by
  apply lowerDag _ _ _ _ s38Autos _ _ _ s38Known _ s38Roots s38Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s38StockWords; decide +kernel
  · decide +kernel
  · simp only [s38Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def s39Mask : Nat := 0xffffffff
abbrev s39Goal : Nat := sGoal &&& s39Mask
abbrev s39StockWords : List Nat := projectDAGStock s39Mask sBase [0, 1, 2, 3, 4]
def s39Fact : (Nat × List Nat × Nat × Nat) := (s39Mask, s39StockWords, 8, s39Goal)
def s39Cuts : List (Nat × List Nat × Nat × Nat) := [s14Fact, s15Fact, s16Fact, s24Fact, s25Fact, s26Fact, s27Fact, s5Fact, s6Fact, s7Fact, s8Fact]
def s39Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[3, 5, 14, 22, 25, 26, 3, 3, 3, 3, 3, 3, 28, 6, 9, 10, 17, 18, 28, 28, 28, 28, 28, 28], rfl⟩
def s39Sample : (Nat × Nat) := (0x381e0c068241a0506838190c0642219048642416030580c0e048340c07088140203, 15)
def s39Witnesses := unpackWitnesses s39StockWords [14876, 277532, 535570, 799762, 1061898]
def s39Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0x7a6a0000530000003b0e01 0x7620198a1988046297c383c96198827870392c1310670e132588620298a1007c2010001f 8 3 12 4 1 3
def s39Data : (Nat → Nat × Nat) := fun i => decodeNode 4 16 0x92c1620192c66206314101f192c26202008101f0 i
def s39Tags := dagTraceTags s39Mask 15 (dagTagBases s39StockWords 0x7fe0ff3101fbc3a878f 0x7742dd1110d0c3a018b 15) 7 s39Data
def s39States := dagTrace s39Mask s39StockWords 7 s39Data
def s39Move0Map (i : Fin 64) : Fin 64 := Fin.ofNat 64 (permuteAxes [0, 1, 2, 4, 3, 5] 0 i.val)
def s39Move0Inverse (i : Fin 64) : Fin 64 := Fin.ofNat 64 (permuteAxes [0, 1, 2, 4, 3, 5] 0 i.val)
def s39MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 64 → Fin 64) × (Fin 64 → Fin 64))) := [((moveSchedule moveStages [9]), s39Move0Map, s39Move0Inverse)]
def s39Moves := dagMoves s39MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s39Autos : DagMovesOK s39Mask s39Goal 64 s39Moves := dagMovesOfCheck (by decide +kernel)
def s39Check := dagCheckNode s39Mask s39Goal s39Chart (dagKnownCloses s39Goal s39Cuts) 10 s39States s39Moves s39Links s39Sample s39Tags
def s39RootAt (token : Nat) : Bool :=
  let s := rootState s39StockWords 7 token
  !dagAllowedRoot s39Witnesses s.2.1 || dagLocal s39Mask s39Goal s39Chart (dagKnownCloses s39Goal s39Cuts) s ||
  dagRef 10 s39States s39Moves s39Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s39RootBlock0 : treeBlock 0 32 s39RootAt = true := by decide +kernel
theorem s39Roots : dagCheckRoots s39Mask s39Goal s39Chart (dagKnownCloses s39Goal s39Cuts) s39Witnesses (dagRef 10 s39States s39Moves s39Links 0) s39StockWords 7 = true := s39RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s39Block0 : treeBlock 0 10 s39Check = true := by decide +kernel
theorem s39Blocks : treeBlock 0 10 s39Check = true := s39Block0
theorem s39Known : Known s39Cuts := extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s8Stock) s7Stock) s6Stock) s5Stock) s27Stock) s26Stock) s25Stock) s24Stock) s16Stock) s15Stock) s14Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s39Stock : Lower s39Mask s39StockWords s39Goal 8 := by
  apply lowerDag _ _ _ _ s39Autos _ _ _ s39Known _ s39Roots s39Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s39StockWords; decide +kernel
  · decide +kernel
  · simp only [s39Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def s40Mask : Nat := 0xf0f0f0f0f0f0f0f
abbrev s40Goal : Nat := sGoal &&& s40Mask
abbrev s40StockWords : List Nat := projectDAGStock s40Mask sBase [0, 1, 3, 4, 5]
def s40Fact : (Nat × List Nat × Nat × Nat) := (s40Mask, s40StockWords, 8, s40Goal)
def s40Cuts : List (Nat × List Nat × Nat × Nat) := [s22Fact, s11Fact, s15Fact, s17Fact, s28Fact, s29Fact, s0Fact, s6Fact, s7Fact]
def s40Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[3, 25, 26, 41, 49, 3, 3, 3, 3, 3, 3, 3, 42, 50, 56, 9, 17, 33, 42, 42, 42, 42, 42, 42], rfl⟩
def s40Sample : (Nat × Nat) := (0x1c0e870391c0c44231088c44229048a4422319068241a05068301904864120b0100c0203, 16)
def s40Witnesses := unpackWitnesses s40StockWords [29240, 291896, 554034, 816170, 1073681]
def s40Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0xd3002c80000002483001 0x4496198804629692c33104a4b04c41792c4b139d880a628403198138c06c2010001f 9 4 12 4 1 4
def s40Data : (Nat → Nat × Nat) := fun i => decodeNode 4 16 0x627192c8620162063141031101b16202008101f0 i
def s40Tags := dagTraceTags s40Mask 16 (dagTagBases s40StockWords 0xff00f8f8c6fc81e77f1f 0xf580e8d0e23c00e21f0d 16) 7 s40Data
def s40States := dagTrace s40Mask s40StockWords 7 s40Data
def s40Move0Map (i : Fin 64) : Fin 64 := Fin.ofNat 64 (permuteAxes [0, 1, 2, 4, 3, 5] 0 i.val)
def s40Move0Inverse (i : Fin 64) : Fin 64 := Fin.ofNat 64 (permuteAxes [0, 1, 2, 4, 3, 5] 0 i.val)
def s40MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 64 → Fin 64) × (Fin 64 → Fin 64))) := [((moveSchedule moveStages [9]), s40Move0Map, s40Move0Inverse)]
def s40Moves := dagMoves s40MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s40Autos : DagMovesOK s40Mask s40Goal 64 s40Moves := dagMovesOfCheck (by decide +kernel)
def s40Check := dagCheckNode s40Mask s40Goal s40Chart (dagKnownCloses s40Goal s40Cuts) 10 s40States s40Moves s40Links s40Sample s40Tags
def s40RootAt (token : Nat) : Bool :=
  let s := rootState s40StockWords 7 token
  !dagAllowedRoot s40Witnesses s.2.1 || dagLocal s40Mask s40Goal s40Chart (dagKnownCloses s40Goal s40Cuts) s ||
  dagRef 10 s40States s40Moves s40Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s40RootBlock0 : treeBlock 0 32 s40RootAt = true := by decide +kernel
theorem s40Roots : dagCheckRoots s40Mask s40Goal s40Chart (dagKnownCloses s40Goal s40Cuts) s40Witnesses (dagRef 10 s40States s40Moves s40Links 0) s40StockWords 7 = true := s40RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s40Block0 : treeBlock 0 10 s40Check = true := by decide +kernel
theorem s40Blocks : treeBlock 0 10 s40Check = true := s40Block0
theorem s40Known : Known s40Cuts := extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s7Stock) s6Stock) s0Stock) s29Stock) s28Stock) s17Stock) s15Stock) s11Stock) s22Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s40Stock : Lower s40Mask s40StockWords s40Goal 8 := by
  apply lowerDag _ _ _ _ s40Autos _ _ _ s40Known _ s40Roots s40Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s40StockWords; decide +kernel
  · decide +kernel
  · simp only [s40Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def s41Mask : Nat := 0x5555555555555555
abbrev s41Goal : Nat := sGoal &&& s41Mask
abbrev s41StockWords : List Nat := projectDAGStock s41Mask sBase [1, 2, 3, 4, 5]
def s41Fact : (Nat × List Nat × Nat × Nat) := (s41Mask, s41StockWords, 8, s41Goal)
def s41Witnesses := unpackWitnesses s41StockWords [29752, 292920, 555060, 817196, 1079324]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s41Stock : Lower s41Mask s41StockWords s41Goal 8 := by
  apply essentialLift (witnesses := s41Witnesses) (cut := s13Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s13StockWords) (by decide +kernel)
  · exact s13Stock
  · decide +kernel
def s42Mask : Nat := 0xff00ff00ff00ff00
abbrev s42Goal : Nat := sGoal &&& s42Mask
abbrev s42StockWords : List Nat := projectDAGStock s42Mask sBase [0, 1, 2, 4, 5]
def s42Fact : (Nat × List Nat × Nat × Nat) := (s42Mask, s42StockWords, 8, s42Goal)
def s42Cuts : List (Nat × List Nat × Nat × Nat) := [s10Fact, s16Fact, s17Fact, s30Fact, s31Fact, s32Fact, s3Fact, s5Fact, s6Fact]
def s42Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[11, 13, 14, 25, 26, 41, 60, 11, 11, 11, 11, 11, 28, 42, 44, 56, 9, 28, 28, 28, 28, 28, 28, 28], rfl⟩
def s42Sample : (Nat × Nat) := (0x703c160f0383c160b8542b160a412290e074301a05068121905038180d04834120b, 15)
def s42Witnesses := unpackWitnesses s42StockWords [29240, 291896, 555064, 817196, 1079324]
def s42Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0x29000108781 0x592c2314a92c26207c38c92c662b4620b02b301f1008001f 7 3 12 3 1 3
def s42Data : (Nat → Nat × Nat) := fun i => decodeNode 4 16 0xc38162b192c5620101f16202008101f0 i
def s42Tags := dagTraceTags s42Mask 15 (dagTagBases s42StockWords 0x7f00e1e1e2386348797 0x6e00a180ea102140113 15) 7 s42Data
def s42States := dagTrace s42Mask s42StockWords 7 s42Data
def s42Move0Map (i : Fin 64) : Fin 64 := Fin.ofNat 64 (permuteAxes [0, 1, 4, 3, 2, 5] 0 i.val)
def s42Move0Inverse (i : Fin 64) : Fin 64 := Fin.ofNat 64 (permuteAxes [0, 1, 4, 3, 2, 5] 0 i.val)
def s42MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 64 → Fin 64) × (Fin 64 → Fin 64))) := [((moveSchedule moveStages [12]), s42Move0Map, s42Move0Inverse)]
def s42Moves := dagMoves s42MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s42Autos : DagMovesOK s42Mask s42Goal 64 s42Moves := dagMovesOfCheck (by decide +kernel)
def s42Check := dagCheckNode s42Mask s42Goal s42Chart (dagKnownCloses s42Goal s42Cuts) 8 s42States s42Moves s42Links s42Sample s42Tags
def s42RootAt (token : Nat) : Bool :=
  let s := rootState s42StockWords 7 token
  !dagAllowedRoot s42Witnesses s.2.1 || dagLocal s42Mask s42Goal s42Chart (dagKnownCloses s42Goal s42Cuts) s ||
  dagRef 8 s42States s42Moves s42Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s42RootBlock0 : treeBlock 0 32 s42RootAt = true := by decide +kernel
theorem s42Roots : dagCheckRoots s42Mask s42Goal s42Chart (dagKnownCloses s42Goal s42Cuts) s42Witnesses (dagRef 8 s42States s42Moves s42Links 0) s42StockWords 7 = true := s42RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s42Block0 : treeBlock 0 8 s42Check = true := by decide +kernel
theorem s42Blocks : treeBlock 0 8 s42Check = true := s42Block0
theorem s42Known : Known s42Cuts := extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s6Stock) s5Stock) s3Stock) s32Stock) s31Stock) s30Stock) s17Stock) s16Stock) s10Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s42Stock : Lower s42Mask s42StockWords s42Goal 8 := by
  apply lowerDag _ _ _ _ s42Autos _ _ _ s42Known _ s42Roots s42Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s42StockWords; decide +kernel
  · decide +kernel
  · simp only [s42Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def s43Mask : Nat := 0xffff0000ffff
abbrev s43Goal : Nat := sGoal &&& s43Mask
abbrev s43StockWords : List Nat := projectDAGStock s43Mask sBase [0, 1, 2, 3, 5]
def s43Fact : (Nat × List Nat × Nat × Nat) := (s43Mask, s43StockWords, 7, s43Goal)
def s43Witnesses := unpackWitnesses s43StockWords [23084, 285740, 547882, 810022, 1069577]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s43Stock : Lower s43Mask s43StockWords s43Goal 7 := by
  apply essentialLift (witnesses := s43Witnesses) (cut := s20Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s20StockWords) (by decide +kernel)
  · exact s20Stock
  · decide +kernel
def s44Mask : Nat := 0xaaaaaaaaaaaaaaaa
abbrev s44Goal : Nat := sGoal &&& s44Mask
abbrev s44StockWords : List Nat := projectDAGStock s44Mask sBase [1, 2, 3, 4, 5]
def s44Fact : (Nat × List Nat × Nat × Nat) := (s44Mask, s44StockWords, 6, s44Goal)
def s44Witnesses := unpackWitnesses s44StockWords [17953, 281121, 545313, 811553, 1073681]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s44Stock : Lower s44Mask s44StockWords s44Goal 6 := by
  apply essentialLift (witnesses := s44Witnesses) (cut := s28Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s28StockWords) (by decide +kernel)
  · exact s28Stock
  · decide +kernel
def s45Mask : Nat := 0xf0f0f0f0f0f0f0f0
abbrev s45Goal : Nat := sGoal &&& s45Mask
abbrev s45StockWords : List Nat := projectDAGStock s45Mask sBase [0, 1, 3, 4, 5]
def s45Fact : (Nat × List Nat × Nat × Nat) := (s45Mask, s45StockWords, 6, s45Goal)
def s45Witnesses := unpackWitnesses s45StockWords [27188, 289844, 555060, 817196, 1079324]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s45Stock : Lower s45Mask s45StockWords s45Goal 6 := by
  apply essentialLift (witnesses := s45Witnesses) (cut := s33Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s33StockWords) (by decide +kernel)
  · exact s33Stock
  · decide +kernel
def s46Mask : Nat := 0xffff0000ffff0000
abbrev s46Goal : Nat := sGoal &&& s46Mask
abbrev s46StockWords : List Nat := projectDAGStock s46Mask sBase [0, 1, 2, 3, 5]
def s46Fact : (Nat × List Nat × Nat × Nat) := (s46Mask, s46StockWords, 8, s46Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s46Stock : Lower s46Mask s46StockWords s46Goal 8 := dagShiftLower (width := 64) (moveSchedule moveStages [9]) s42Stock (by decide +kernel)
def s47Mask : Nat := 0xff00ff00ff00ff
abbrev s47Goal : Nat := sGoal &&& s47Mask
abbrev s47StockWords : List Nat := projectDAGStock s47Mask sBase [0, 1, 2, 4, 5]
def s47Fact : (Nat × List Nat × Nat × Nat) := (s47Mask, s47StockWords, 7, s47Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s47Stock : Lower s47Mask s47StockWords s47Goal 7 := dagShiftLower (width := 64) (moveSchedule moveStages [9]) s43Stock (by decide +kernel)
def s48Mask : Nat := 0xffffffffffffffff
abbrev s48Goal : Nat := sGoal &&& s48Mask
abbrev s48StockWords : List Nat := projectDAGStock s48Mask sBase [0, 1, 2, 3, 4, 5]
def s48Cuts : List (Nat × List Nat × Nat × Nat) := [s37Fact, s38Fact, s39Fact, s40Fact, s41Fact, s42Fact, s46Fact, s13Fact, s43Fact, s47Fact, s10Fact, s19Fact, s20Fact, s21Fact, s22Fact, s44Fact, s45Fact, s11Fact, s12Fact, s14Fact, s15Fact, s16Fact, s17Fact, s23Fact, s24Fact, s25Fact, s26Fact, s27Fact, s28Fact, s30Fact, s31Fact, s32Fact, s33Fact, s34Fact, s35Fact, s36Fact, s0Fact, s2Fact, s3Fact, s4Fact, s5Fact, s6Fact, s7Fact, s8Fact, s9Fact]
def s48Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[3, 5, 14, 22, 25, 26, 41, 49, 60, 3, 3, 3, 28, 38, 42, 44, 50, 52, 56, 9, 17, 33, 28, 28], rfl⟩
def s48Sample : (Nat × Nat) := (0x703c1a0f0583c130f0383c1c0e8643a150e870391a0d86436130d86835190cc70311a0c46431180c44231088c4582e150b84c2e160b4542b1c0a45829150a45029108a412291309c48251089402251308c42230e078381d1c068641a0e068301a09068141a0306838190c0642219048640219190584c160e0582816090580c161a05428150885402150c04c24130884c04130084c0c0f16038540e0e038140e048380c0e01038120d00834540b0c02c140b0482c020b0301c42050e01422050601412050301408050081400051080c30030900c22030500c12030100c0203, 99)
def s48Witnesses := unpackWitnesses s48StockWords [29240, 291896, 555064, 817204, 1079340, 1341468]
def s48Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0x585d0b00ad60006bec500000afa0400002bc88578c1aed135c946b8e156fc8adf0200002b6e3d6b4aacf1f59916b1a656301ac28f57446ad64d584aab00200002aac5552cb000015490aa8c1d4e0ea9b8200002a5e400000a970352526a480d48430000151532a280d44c1a868d50c04000000000a85835080c000053f4b0000000000000053e83a7c834f70a9d6600000a730a000000000538c3000014e00e9a66d2f17a5d834b320000000000a57894aa16950152982a51874992a9263000000000148a24000000000a418e00000000000000a3d1346d368d02d1886a2f094427287c250c0ea150c00002846380000a0e8d4132a82018000000000000028143501c3a02854020e7e28cfbc29f3913e40e7a0a4f1c99e2073c20a77054ed829d6933aa0e75014e78a9c2b3380166f824dec19bd033731e6de24dac49b28d3640400004d8c100000000026bc2800009ae053522a6a20800009a8020000000004d3040000134a0a6824ccc8f998833292000004ca01000013241264024c74398a133130400004c1cc983033050660224bbd2976852e61e5ca0800009700a000025b23cb54400000000025945cb18495f112bd0400000000095b8c00002564280000000012b00a5504000009518a0000000000000094d1200002526380000000000000000004a40300000000000000000009468727e3e4dc849b02930972600400004968600001255164a80c9308000012451c00004910100001243064801800009199a00002464080000913972211a44008000090c100000000004854300000000024049c800200000000023f82000008fc091ee2a3d22800008f402000023ce0c78078e2b71c1123628000008d60b1aa0a3463c68030000119d0e32e3465818c6140000230c3461028bd151780a2ea1800008ba0200000000045b8600000000022d81000008b4871574a2a81c54c1000000000229c28000000000000022922c51c28a3031334e262144a0900000000022462800000000000000000044689000011170c00004424e000011060c0000441020000000000000043fc58762600000000043a438718d0e10800000000086c12000021aa18000086984000021a2100000868020000219c142fcf000010bd08000042f01000000000217218000085b850ad2a128cc24828488308a1e1083420c10000107d1a0f028000000001077060ec0c1bc700001066260c814180482b92000020aa1414050000104e0a09a0800000000104b0a09214114482203042080000410418200200000000040f040000103b06062540c018168702a0c000040a02813050240a0441000008108301c140000406c18081700041ff43000007fc04ff609fde38000000000fe62400003f9410000000001fc223f7c27ee84fd71800003f5817ea04fd305fa40800000000000001f9e1800007e702fc819f8c10000000000fc30df8408000000000fc10400003ed8b7d2a2f9541f280be4047c704f8d0400003e3017c114f810400003ddca00000f760400003dd417b98400001ee40bdc027b0200000000000000000000f5e09ea463d2c700000f4a040000000007a18e0000000000000000000f286c00003c9827928200001e44180000790820000000003c80178e08f181000003c5c17888c00001e1e13c3427860200001e160800000000000001e0a30000078184ef82ddee08000000000ef605de61bbc420000000001dde10000077702000000000000007740c00001dce0bb64e76b0600001da81000000000000001da413b28800000ec51400003b0c200000ec205d763ba662744a000001d0633a04273a98e720dcdc2398cb72f0ae5c09ca06393827258600001c9408000000000e4221c8208000072002e3e08000038ec371522e270c0000389810000000001c422800000000000001c382b864370c02e0259bf248000000000df4140000000000000000001bd8437a8200000ddc39bb410000000000dd6100000000006e908dbf4db7c0800000000000001b7618000000000db80c000036d826d710dab0c00000000000000da80db4820000000000da10db286b644300000d90040000000006c60800001b121800000000000001b0c1b5f496bb8c00001aec08000000000d730c0000000006b884d700400000000000000d691c00000000000000d65100000358c26a8a4d462da861b50816a08200001a782b4ec100000d380c000034dc16980e000000000000006948ed270800000000000000d250800000000068b9c00001a2818000000000000000000000006870c00001a18133e1466fb2cdc0d9b21b360166a86cce1d9981332046610ccbf0d97c0b2ec365c060000196e08000065a06caf1595c08000065586ca5199480b28c100000ca20594010000000000c9d0d93808000064d82c9a040000326026459a000000000321c464302c8505908080000641040000000000000000000c7c198e4531c4163784000018dc0b1b4100000000018d02800006338200000000000000632060000000003188200000000000000317c300000000018ba13125461ba40000186038000061782c2d098502b098260e14c190d82438000060786000000000303426030ebf8397ee0afd815f596000017d40800005f3860000000002f8465ed0e000017b20af5c2000000000000002f58100000bd50400002f5015e70cbcc080000000005e28ebc20c0000000005e004bbc1000002ee4300000000017700800005db82bab317540aea0200000ba6080000000005d204b9e180000000005ce04b9b040000000005cc84b97097242ae441000000000000002e34400000b8c0570e2ae1815c20400001706080000000000000170212df055bd04000016f20800005ba88000016e612db8500000b6b0c0000000005b484000016d00800005b382000016c622d689000000000000002d5455a126b3d1400000000059a12b301165042c94359202b230400000000000000b1f116342ac64158c02b131400002c40300000b0d0d60e32c18158186b000d5fa18000057e02af61800002bcc300000af00d5de08000057702aed0400000000057584ae32000002b74600000ad71800000000000000ad40d5a608000000000ad00c00002b3c1000000000159a10000000000000000000000005640aabd2c00002ae0500000ab31400002ac8100000000000000000005570800000000000000556040000000000000000000aa90c00002aa01000000000154c12a64d54698000015102a9e1053b82a7508000029d0153610a6a08000029a415320aa62094c20a980152f82a56254907291c152302a450400000000000000a3a2d456780000515020000145010000051382a260544810000051182a220543c20000050e82a065c00000000000000000014081000004fa9e000013dc380000000009ec080000000004f11400000000027841000000000000002711d000009c10d3800a6f82000009bd05378080000000009b324000026c03000009ac1132cb264844c78698e053103261434c088979212f00a5d8200000975052e808000000000970100000000004b7049632c0000258424a72694c080000252c14a5029490528c1800004a28293f18000024f8149e820000000000000049c8893804000024dc149a84000000000000004998492f100000000000000092d0925808000048d2491418000024482000009082920e080000482840000120028000047e0800000000023e8200000000011f010000000000000011de4800004768400000000023ac246ba88d6051aa0a350100000000011a21a3305000008c810000000000463828c40c0000230c1460840000000002300145b1400001164200000000008ae10000022b024530c0000114a080000000008a111116b2224244384883111040a204143f0687c090f60a1e8143a8a000010e2221c0143704000010da0a1b0100000000010d218000000000867090ba50000042e02000010b412164100000857090a81a120c42382846040000211410000000001088080000000000000107e2800000000083e05068520c430000082f080000000000000082b10000000000413880000104c0a070a40d820000103210000040a0a812090220a03c20000080e0501a080000000000000100a4000004018400001002100000000007ff0800001ff423f71e7ea1000001fa41000007e804fc82000003f1047e104fbc19f741000007dc04fa84000000000000000f9e29f3810000000000f98100000000007c90cf7e5000003df0200000f74200000000007b70c0000000003da8400000f680800003d90400000f5831e5d53ca8400000f2809e4c1000000000000001e4423c60a7698c00001d9c23b10a75c18eb609d6420000075804eae0800003aa8475014e8e4800003a28473f18e7c09ce4539c0273704e6c09cd02395147290400001c9c23918872204e420800003900271e08e3a09c6c20000071a04e2e19c3c83870270d040000000000000070b08e0e21c1810000070504000000000000007011000001bfc20000000000dfa11bd09000006f10cdde100000377026e91400001b944000006e40400000000036e100000000001b6820000000000db0100000000006d50cda8080000369820000000001b442000006cf08d9039af0c3579a69d4800001a70134d0469418d2411a4413478468e04d1a09a3013430c67c28cf4119e410000000000000019c093321800000cc60800003308400000cc008000032f8265e04cb810000032d0465808caa1800003298400000ca40994020000064d0cc70a80000000000000000000000031a8600000c526189050000000000c441000000000061c180000000000000000000c04d18002000005fe08000017f022fc085f704bec08000000000000000000000002f88a5e920bd00979432f106000000000178020000000000bbc1000000000000000bb6197507000005d10c0000174010000000000b9c11708c2df8600000b7c0800002de825bc04b721800002dc0200000b6c1000000000000000b603000000000000000b5c1166940000000000b2e1965030000059208b220964012c70458d04b161161460000058404b060800000000000000b040960410000000000000015fc20000057d08aee3000002bb0257504000000000000005720cae209588f2af0800000aba0800000000055b080000156812a91054f0c0000153032a58254a04a920951440000054404a74514e0229b8253508000014d0129982000000000000000000052a2400001498429282000000000000002918400000a4409474528d845180c00001458228a8200000a2809440427fa2000009fa10000027d844fa0400000000000000000009f0113c472750e00000000013984271864e204000000000270040000000000000026d8a0000000000000026c06000000000135822641c4c60898a0930c2000004c204982080000000000000097048000025b0400000968112cc1000000000095e20000025684000009561126d024c840000092e11258100000000000000124c3247880000091a100000245840000000000000024484480248bf091742000004561c8a03000002278244e04000011341225844490887e50000021f0243524868090b8600000000000000000002158641a4483010000000000417048203903c12070200000000010302204864070800001014220088000007fe1000001ff02000000000000001fb8e000007ea10f98f1f204000000000000001f1823dc1c7b02000001eb043d01879e0800001e702000000000000001e40c0000000000f1821dc1c3b7047681800001d8860000076008ea861d4040000000000e9821d282000007480800001d0860000074008e7c10000039e0400000e6c31c9900000072408e3840000038c0871410e2411c40237f2400000dec41bd02000006f2080000000003751000000dcc21b512000006d20800001b3063650400000d8c20000035e1400000d7410000035b086b40800001ac04000006a628d01319f8233d0800000cf0119d820000000000cd85000003350400000cc44000000000000000cbc2197020000065a08ca44000003270863078c486000003110400000c4010000030f0400000c3810000030d0400000c3011828e2ef585c660b491168042ce0858850b0c115f882be04572280000157162ad045522000001530629b2c53210a58300000295045241800001488228e0c4fa88000013c88000004f0089d430000000000000009c051370426c084aea895421259400000000009185000000000000000000011e92000004741800001169a00000454180000000000000044a280000111842114842008000010782000000000083030000020a084044000000ff86000000000000000fc8c1f60c000007d410f498000003cc18000000000000003c22800000ef06000000000077020e9920000039e200000000001cd0800000730100000000000000000000e19200000000007003000001be08000006f020d4a61a70833a5000000cc88198040000065820c88a190040000063040000018b040000060c800000000000000000000bd12000002ee18000000000000002e8180000000001673400000590300000000000000058040000015e082969852420a3061450428610504209f840000027c084e060000013704000004d810000013408266084c42000001300425e0800000000012e0425030470c08d040000000000458408a04000000000000000888600000000000000000000000021c18000008682101301fe103f81000000fd04000000000000000f61c000003d41000000f308000003c42000000ef081c468358c000000d2101a2083401066080cb04000003203000000c704000003007000000000000000000005c100b608000000000000000b4080000000000539a0000014a1000000000000000142200000000000000013c18000000000000000000025c704a84000000000024c200000092040000000000000009008000000000042180714c000001a48000000660c00000000003282000000000018c200000000000c4080000000000600800000000002f82000000bc08000002e82050340000013820000004d0400000000002488000000000011c200000045080000010c201c1602060002f80001 0x304cf45c063d110c0c4342cb0fd04cc3940630e2fa4943be124fcfa49373e124ccf2e92d3b4a4b2ad20432b480dc93002b098002304af45c05bd110bec4342c30fd04ac39405b0e2fa2943be0a4fcfa29373e0a4ccf2c92d3b424b2da864336a18dcd5a62b3251882ad03432b40cdc92e32b1788c7c25e3144358078c92620c053d110d2c3841024b0f2a6203560cd4c9031424b00d492a01d178004c25c008c04bd10ece92cc123d17010f44433b0fd0ccc3840fa4b2f9e643bdf98fcd5863543298ccf286213b31882acc04317780d492601f177004425a008c03bd13046f45c033d110c6c3840f24b2f9c64324b18d4eca6201778cd4c8e314c113d1700af4440eb0e2f9a643bdf18fd0d06293c99884ec8620b698d0d0c83293558c7cc8c314ab2810d0c4029249007c5da01309600210aec3c09580210acc3c3b1a4b0d5462b322988092232b1760c7c2543144300078ec492c42f3d110ba63f3c91884ec2620247807c5d60110948020f226213b018810b83413548c7cc88314247007c69601b175004c3b600909400210bf25042dbd210aa9303f6992cf1e6213af1880e1034d3530c7cc863142da812c91001f1a5006c5ca0130ec802424c00842bbd3109c9353aea4b105e03509280210acf4c426a4d4f1c92d3ae24b108863535298acc846204170cd490e32b1720c7c24831442c80782460083ada4b0d4862b320988090c32b1718c7c24431442b80790acf4442a24b0fd863f42818acf1a6213ad1880e083414240cacd4631f3200c50b6803f41b80ac90001f1a4806c5bc0130ec00242420083c624b4eb292c35118acc7e62023f0cac69032716e0c7c3ae3150900c510a8c403c5a4b4eb092c35098acc7c62023e0cac68e32716d0c7c3ac31508f8c510a2f4c428b0e0f146203500cd508e32934e8c74c7a31423d00d506802923b007423c0084293d110a0c4c3c49880d3e3414230ca4d3831d31e0c508f204141980a48ea01d08e8020c76620427007b034f4440d30e0c74620426c943032f4442630e103292c3f59928f106203818d34d3c33534d8c74c7231423c00d48e801d16c004c238008424bd31092c3835018d508e6293ab98805ac03541900a45a401108d802108e94c4253d11090c4c34f990508c6293ab18805aa04141880a45a201108d0020eaa92cc0bbd1102ec383aa24b1089250c0b3d11086c3840b24b0d3c63542118ccf0e6213a998805a8035239007c5a001108c8021078c5841d3131072c4c41b18a4ea462041f8d04c703140ea8021070f4c41db0f107433531b8c503a800841e3125072c4841c30e08f463541a18a4ea262016b0cd506432931b0c5059c0120e9802106cc5441ab0f106894c166804106494c1660041080f5541f3d5107af4441bb1308f264141998a4ea062016a8d0506232931a8c505960120e90021054f443a7a4b0c686201650c7905e01ec0a4941058c3840a24b1055250c09bd11026c384174943024f44416b12d056c49414b0e102492c23c18d4e9c6203800d345a83353198c505920120e880210b1250c08bd110aac40408b0e10a692c3f4992d09e62b42598a4f0c6213a69880dfe34d4228cad08232934d0c7cc643142d8812d06002b41400a48e201f1a0006c5900130e8002423000808b8c530092503a630e0d32937318a4b08e063716398ac22c62041300a9048641318188104634108a8c51038f483a5b0e0dfc959317a4b0228620c01bd10c5c620c013d10e9492cc00bd10e9292c3169883000f4441024d4e9092c40f98d4d3062b316188103c3352378cac58c31f0898c51036c413a3b0e1030941315a4b102a6410891881036f4440d30e0f0a92c34b98d4d2c62931518808dc3352368ca422231440c3d1102ec3834ba4d4e8c92c1628cd458831d0880c5102af4440a3125026c3823724d4e8a92c16298d4c526201618c7839e31440e3d110329353c224b4e8892c40b18d4d2a62b31418810243352360cac67c3271610c7c39c3150878c52ffef4438c1880c4e314160804c21c008bff3d12f7a93f3c1a4b4e8692c23580ac21a008bfebd10e8492c3131880024008412c941044f4b410bd16ff8f4440eb129022c3e3f4252ef98943bde24fcf6c9313c124b4e8292c37e9936da464334a18acc4a6202d80d2eac8343a7a8cfc9e03312350cac67a3271600c7c39a3150860c5102002a407807901c0123fdbd10e80c382348cdc2163144023d14ff4f44be5b10ef76c3f3c0b0e4e7ec38b68a50cd2693731224b2ac664323418dc57e62b085188101802a401b0e0d2464131198808ce3412330ca4212314404bd11004c383492504e7c92c15f0d0457a31d0840c5100ef44400b0e08ce94139ea4b057c6413111881000f4440524d4e7892c40418d4d2262b310988100c3352328cac57831f0838c50e76f4431030e020c92c401b104e74c384012504c3e92c400990420a620b8ca4b0c3c6200820c50e72c380818c50e70c3830ea4b20263144024941000f4abdbb0f4f00c3939bb0e0df894d34824dcc3892ca7898f48c863719e18cc57662b0e618842046203ff80d8ffc02a3fe8078e6cf440809880efef4539abd10d1ec4330db0e08c694315d24dc20092c3fd80d8e68f4430d30e01fe92c3fd3d10fcec3f3bf30e4e66c3837da504d1c93730ca4b0b5e63f23118dc67663315c98ac39662107f1880fec3373f98cacfe231fbfb00defe602bbf8807cff20133bea4b4e6292c34698acc306202308cac67432715c0c7c39431507e0c50ef8c3830ba4b01f662030b18801f43143fb3d10feac3e3bda4b0d1662b30a98829e833f22f0cac56e31f0e48c541f03143983d101ee6203f9bd12f74c3f3bd30e4e5ec38a798cfc8ba33719c8ccc39031507b0c50e5cf4430a30e038e620396b0e0c2692c3f8bd12f72c3f3bcb0e4e56c3834524dcc2492c3f818f88b833715a8cac38c314405bd1100ac3f3fe30e4ff0c383f324fef94937bdc24ccef092d39524b0df4641b6818dcd1262b3089880b5c33fab10cde9e433322d8cac66c32715a0c7c38a31507a8c50fee0373fa00acfe401f3f7804cfd8c3c3f28c74c203143ee00741e80083f20c74c1e3143ed80741e60083070c50c1a3143f63d30fd69343f518d0fc631d3060c50fb401d0790020fc46293059880fb23290788c50fc293530524b0fb06350781880fcef443f018a4c126203eb8ca456631f0778c50fc8c3c3f23d30fc2f443efb0e05643351580c741dc314befbd10fbec38bf13d16fc0f443f2b10cfc6c3f3f130e4fc0c383ef24b056202915780441da0083edb0f0fb6f4c3ec3d10facc3815918d4c10620beb3d10facc38becbd16faef443ee310cfb4c3f3ecb0e4faec383eaa4b05623293038c52fd0f45bf33d10fdac433f4b0fcfd0c393f330e2d983433660cdcfba31d3030c52aaa0432aa80dcfa801d157004c1d80080758020f972503bba4b2d9664f3029882aa834f1568c7c1d43143e90078fa0c483e78d04c083143e701041d20083bb24b0df265930198801d03143bab0e0c0492c0739880f972503ba24b0df064d33618acc026201fc8cac55831f0e20c541cc3143b99882f8a6413e318d4ee4620b630d04f923353358c7cc003143e400d47f001f155804c3860090728020bfe3142ff0c50f8cc48be2b0f0f8a9482fe8c50fa32503e6bd2cf98f453e53d10f8ec3e3e2190cee262037b8d36d8a3433340c7cbf83142d6812ea9c043a7780fc7e601f152804c3800090710020f560290708020f772503da98a4bf66203d50ca454831f0700c50f8401e2fd0c50f806403df8d04bf23143d480741be00837b1964f686292fc18829da3493d40ca41bc3143de8078f669352fba4b0f4e63506e9880f772503dbbd10dea64d3d918a4bec6203d30ca454631f0df8c541b83143dd007cf720133d8a4d4bea92c3d298d41b66203dbbd10f606292fa18829dc33f3d20ca454431f0df0c541b43143d9c940f672503d8bd10f5ec381508cd453c31d06c8c50f62f443d730e054033514e8c741b03143d7bd10f5cc383dac940f68f453d93d10f60c383d6a4b053e02914e00441ae0083d3c940f3ac382f9988053631e3d58078f4f2503d2bd10f44c493ce30e0de864d15098d4be462014d0c7837a3143d2bd10f42c493cdb0e05406352f8988053231e0de0c50f452503d0bd10f4092c3cec940f38f443cdb0e0f552503d4bd2cf50f453d33d10f48c383d1a52cf3e9493cf24fcf3492c3780d36d8634314f8ca4be031414c00483760083e0c940f7cf4b3de3d14f70f443db30e0dde34db610d0cf5831d2f78c50b5604baa6010e9d003f3cc807452e0130dd00241ac0081f90cd41aa314bc0c940f1cf4b3c0bd12eeec4e3bbb108cce9352f724b07e263514b18ac1a86203cb80a8bda6203caa4d0f2863533318a4bd86201f80ca41a63143c91934cca6292f598807de3290690c50bd46203c8c950f1ac3c3769964cc86292f498807da3290688c50f200483c630e0f149363759934cc66292f418807d63290680c50f18f4c3c53132f0af443c2a4b0bce6203c75572f092503c6bd30f08f443c5b0e0f129363c424d0dd46593c398d4cc46292f318807d43290678c50f0ac40bc04940f08f4abbb3138dd2959330a4d4bca92c27318f47d26350671880e300343c180a8eff250bbabd38cc0c412f230e07d0941066a4b2e320403bfc940dd0c4d32fb104bc6c381f3a50419892c3be0d06ef80413be3d10bc492c0659880f032503c03d14efcf44bba3108dce94db60a50ccbc9352f0a4b2a96643a7398fc7cc63514a98ac3726210651882ee033e3be810cef60353bd00acef201f3bac940bc092c3bac940dcc94d2efa4b0192620b5e9904ee66352ef18801903143bbc940eecf453ba3d10ee4c3e3729936d786432ee9882a8e3431498c7c18e3142ee24b0a886410631880ede32a3b68c78edef443b6bd10ee0f442ed9880a863351490c7c18a3143b70078ed80123cb4942f26f4bbc13d16ef0f443c9b12cf1ec433c330fcf04c393bc30e2ee29423b8a4d8dc864db5c990cd7263732d98a4bb46202d50d2ea84343a728cfca843372728ccc7b03291478c7c36c3150610c52ed603e3b580cae80f443aeb0fce80c380608c52e98f45b9fbd10ec6c433ae30fce98c3939fb0e2d7094335c24dcbb292caa0990ca8263714718ac180620b928cfce4a3333b480aae7cf443b3b0e0e9492c1468c7417e314b9ebd10e9292cb9e3d10e90c383b318a4bb06203b28ca451831f05f0c50eb6c3c2eba4b017a6203b13d1051631d05e0c50ec26412eb188051431f0da8c5417631438b003cbaa92c3b1c940ec0f483ad24c0dc264d2ea188051031f0da0c541743143af80f4e2a00f3adbd30eaa9352e9a4b0e9e63505c9880eba02a2e924b01706203adbd10eb292c36f1904eae62b2e89880ea232b1430c7c36631505b8c50e2800f2e824b016c6203acb100b9e92c05a9880eaec4c3aac942e8cf443aa30e0e8c92c1428c741683143a93d50ea2c4c3a7c942e8af443a2a4b0eb9250ba23d10eb4c403a230e0eb092c36e9934eac62b3a998a4b9c6202d40d2cea032b3a70ca450831f0d90c54166314394812ce3c025389803ee772502e6b0e016492c3a3bd22e74f443a524d4b9892c3a498d41626203a3bd10e8c9352e5a4b0e8a6350581882e72f440578c52e70f443a64940e96f45b9bbd10e90c4a3a230f8db894db5ba50cb9492caa0190e9c863f27098c450662b0d8988415c620b920cfce403313890c6ce8602a3a10078e6cf440569880e76f4539abd12d6cc432e4b0e2a7e94314124dc15892cb9198fce8003639d3d10e7c9352e424b0e7a6350559880e7725039d3d28db6c4d2e3b0e29c493d05524b2e4263d39c80d8e7002a2e33d10152c3839b0108e6af4436d3104b8ac382d3a4fc5029370d824b415092c39418fce226273980cdce5c32bb9800dee5c02b39a004cb8892c0539880e6433d3983d1014c6203973d10b86c38396a4f835e6203960c94e7ef4439e30fce6ec39399b0e0db2941b5aa4dcb8492c2d318fea7c637a7198cc50062b0d7188414a6203938cfee443333880c6ce6203739780ace5601f3943d10b82c3805224b2e4ef44394b0fce4ec382e024b04fe62b0519880e472502dfb0e0e47250390bd10db0c4d2df30e0a6694105124b0e3a33638d8ca8e32314390bd10b7ac38050a4b0b7892c38f80a8e3af440500c50e36f4438cbd10b76620392c940e48f453913d10e40c3836ba536d669432dd24b2a6c64329918d44fc62b04f9880e3c03e38e00a8e3401e38c0020e2d25438a30f0e28f4c388bd10b72c383878cdae1ef44387b0e2e24f45b883d10e2ac43389b0fce24c3938830e2d6094335824dcb7092c38700a8ed0f44bb230fee82c39b9530e0ec893f3af24dce9a9333a0a4b4e5492c36b1906d5e63735798acb6e6202d28cfea62337a700ccca6232b2700c9c4f631f0d58c5413831439300fee2e03338b809ce1a00f383b0f0dc692c38330f0e16f44382a4c0e1463f3771884dc46201eb807c136008384bd20e089303769884dc26201ea807c13400837024b0e0ec3838318ccdd862136f98807a801f04c8020e0ac3c3759884dbc6201e9007c13000838130e0e02c483823100e066293751884dba62038000a47a201f04b8020dfcf45b7e3d12df2943b7b24fcdd292d36e24b2a603431e80cac12c31436db0e012a62037430e4db4c381e798dc12862037e30e4df6c38b7c24dedea933373a4b4db292ca978cdc79c32b0498c50dcc92c0490c50df2f4537c3d10dca620a93010c12200837a0ca4120314379b120de6f4437924b0de8f44378a520decf4537abd10de001d0478020dd8c3c3774950dd6c3c3763d20dd6f4c3743d12dccc421dd98d411c6203733d12dd2f45b73bd10ddac4337530fcdd2c39373b0e2dca942372a4d87703290468c50dc0c3c371bd10dbe9300460c50dc4f4836f24c011631437030e011431436fb0f011231436f3100110314b6dbd1010e62004324b0db6c3936d30e2a4a6370429882db033336c3d12db8c39b6cb0e0dc293736ea4ccdb892d36ca4b2a423372908cac108314b6b80ccdae027b7eb0e6df4c3838424dcdfe93337ea4b4df492cb7b98dedde63337b98acdde6273721884dac620a9000dca4002b1db807c106008368c940d9694f35c24b2a3e34f1db0cac10431435ba4b010231435b30e0100620368c940d8292d35aa4b076a32b19a8c9c35431503f8c50d8e64136798d4d8062135a1880d9c0351da007c66601b0d480240fc0083653d50d95250364b0e0d7e62003e8020d7c62003e0020d7a62003d8020d9755c3643120d8ec3c3632520d7862003d0020d8893c36180740f200835d8d20d7c94c35fb120d7cc3c35ea520d76f44360c940d80f4a35e253875232903c0c50d7403c35b49400ee62035b49400ec6203590cf40ea3143593d10d7125035bbd14d6af4435a30faa32343a6f8cfc35031503a0c50d6603f35880c4d6000f36a4940da6f4b3693d14da0f44366b0f8d9864b362990cd8463f35c9884d5e6202d2012ea30043a6f00fc75001f199006c34a0090388022d33251b49c940d54f4f352bd2cd32f45349bd12d06c4b341b0fcceec38333a4b2a2e34f28b8d0c4863351ca8ca440a31d0380c52d24f44b48c940d30f4435624d0ccc6203523d20d50c543329880d512503555570d53254351b0f0d4e94833b24b0cc862012080a472601d10180440de0083524960d4925035130e0d4093633aa4b0d3a636331988047e0291c880744020110370020d44f4c3503132d2ef4434ba4b0d3ac4cb4b3d10d2c92c352d572d2b250351bd30d2af44350b0e0d3e93634f24d0ce892c34e18d8d366343311880b4605711f00a472001d10000440da00834bb100d2c94034cd572d2125034c3d58d2af4a340b0f4ce6c38330a4b09b833d11e8cd471e3290ff8c740d8314347c940ce4f4433030e04786411c718d43fc6290359880d24c40347c940ce2f4432fb0e04766411c698d43fa6290351880d27250348bd2cd20f453473d10d10c4bb43310ed04c3fb3eb0f8cf2c3933830e2cd894332f24b0b4434ba8b0d0e9ba33f32d0cdc4723353288ccc73432b1c60ca43f831d0d20c540d2314346810cd1803734580acd14013b444940d10f4434030f0d0d250342bd28cfe9303403d30d00f44341d570d05250340bd10cfec403352504cba92c33e0cd40d031433e3d10cfaf4433498d4cb8620a6d00fccf60290338022cf325033cbd12ce52503393d10ceac3c33abd30ce5250338bd107166350fd98a40cc6203378c7acdef44337b0e0cef250b39bd16ce0f4433b310cce8c3f339b0e4ce0c381c50ca43f431d0328c50cdc01233530f0cd4f443364940cd6f4a334a4c2cc12503303d10ccb254331b0f0cc6f4c3304940cbef44b2eb0f84546350fc98a40c862032ebd10ccf250b333d2ecc2f45b2f3d10cccc4b332310ccc4c3f330b0e4cbcc38b2e24f8cb89321138ca43f031d0318c50cb2f54b2b3d20ca0330b2cc940cb2f4432b3d10caac38b2d4940cb4f4432c3152caec4ab2a3120caec3e32a30f0c9e02432819007086340f898a2c9c34c3290042ca0f4432830e0c9cf44b28c940ca2f443278cd07063280f80c72c9a04c3268100d5b250b55bd2ed28f45b44bd10d56c4b353310cd34c3f34a30e4d12c38343a52ed08943b3f24fecf493e34224dccfc93333d24c8cf092d336a4b2cd064333418dccb66202d0812ea1e043a6c80fca1e03726c80ccca602b11300a4c980271cb007c70401d0f780443420090300022c62f45b123d10c8ac4332130fcc62c3931230e2c0a943afda4fcc0a9372fda4ccbdc92d2eca4b2a1c64328718dc70262b02f9882c46f44324b0e0c5c92c2f6988070031d02f0c52c44f44316a4b2c60f45b10bd10c58c38b02190ebf263f32418a4bd86212ec1882a1a3433238ca46fe31f02e8c50c82c3c2eba4b00b86202f59884bac6201bf0c7c0b6314322c940c88f4832024c0c2064b2f49884ba86202d00d2c6f831f1988c6c34031502d0c50c82f4c31da4d4ba692c31a18d40b26202e924b00b0620320bd10c7e92c30798fcc7a62b2f41884ba26202cf8cfcc6c32b1bd0c7c66031b0cf8c540ae3142e824b00ac62031fb100b9e92c02a9880c7ac4c31dc942c54f4431d30e0c5492c3071928bce6201bc8c740a831431bb130c6ec4831c3d50c6cc4c31a4942c52f44314a4b0c85250b143d10c80c4031430e0c7c92c306192cc7862b31c98a4bcc6212e71880b3834b31a8cacc663291bc0c7c65a31b0cf0c540a6314b104940b9ac3802924b0c56f48b0fbd10c5c9352e624b0c5a6350289880c56f4431524d4b9692c31498d40a0620b0f3d10b766200278c52c3af44318c940c60f4b317bd16c38f443163128c50c3e305a52ec06943afc24fcbe89312f2a4b4b9492c2cd992ea18643a6c18fc9aa6311bb98ac6586270ce988409c62031380a8c4c01e3103d14c36f44b01310ebeec3f2f230e4b92c38a85a50c6ec937026a4b0c3ef44311a4d4b9092c31118d40986203104940c3ef4aafab0f4b8ec38a6b24f409692c30f00d8c3a02a2e33d10094c3830dbd10c14c3f2f1b0e4b8ac382cd24fc6ea937195a4cc33892d024a4b0c2e33730a0caec2e037b0a00acc340132e224b009062030bbd10c2cc3e2f124b008e62030a3d10b86c38309a4f83366203123d10c42c3f30e30e4c32c38304a4fec02937afb24ccbc292d2e124b0b3263fa8518de9ae6331ba18ac6506270cd188408c62030c00dcc2a02b309007cc1ec3c307bd30c1c93430698d0c14f4430418a408a620b043d10c10c38b05bd16c12f44308310cc18c3f305b0e4c12c383038c740883143014940bc092c0219880c052502efa4b0084620aff1904bfe6352ef18800823142ffb122bfcc3c2ff2520c0b2503023d2cc06f45300bd10c00c3e2fe990cbba6202cc0d2ea04343a6a0cfc6bc31f0cc8c540803142fbc940be662901f9880bf46402fbc940beaf442f918a407c6202fabd10be262901e9880be72502f93d10be2c382fdc940bf2f4b2fc3d14becf442fa30e0b2c34ba690cfcbe031d01e0c52bc92502f23d12bc0c4e2f031086ba93501da4b0bda9342f5c950bd0c3c2f50120bd0f4c2f3a4d0b760342f24940bc6f44aefb1086b893501d24b2bb833e2f100d4bc12502efbd10bbcc3e01c9880bb8f4401c1880bdd250af63d2ebcaf45af0bd10bd8c4b2f4b10cbccc3f2f2b0e4bc2c38aeea508bba9362ca992e9a263f26898cc6b062901b9882bb603e2ed80cab9af45ae4bd10baec432e9b0fcb9ac392e4b0e2a02943280a4dc06c92cadf8cfcb7e333ae43d10b98c3801a9880ba4c3c01a1880baf2502eb3d20ba29300199880baa03d2e93d30ba4f442e824b00646202e83100ba7250ae5bd10ba2c402e5b0e0b9e92c0189880b780252e6c942b8ef442e63128b96c3e267a4c406092c2de8cc4b8cf44017b0e0b8cf4401730e0b92f442e430fcb8ec392e2b0e0b2893fa8024de9a09330cc24b405a92c2e08cfeb7c3332dc8c9cb880372e180aeb82f442e0b0e005892c2dfc940b7cf442deb0e005692c2de00f8b76008adcbd10b72c382ecbd12bb0c3fae530e6b84c382ec24fcba89372e724ccb9492d2e124b0b2663fa7e18de99c63327e18ac99c6270cb98840546202e000feb740332dd009cb7001b3253d12c8cc3fb12b0e6c22c3832324fcc8693731924ccc4a92d308a4b0c0c63fafe18debde6332fe18acbde6272ed1884b6e6202c90cfe9f6337a668ccc9f632b2668c9c6ae31f1938c6c32c3150148c50b68c3c2d01880b0401e2cf9880b660342c00078b3c3142d9a500b526202ce8c50b68f4c2d424b0b4662b2ce1880b640342c880a8afe01e2cda4b0afc32a2d3bd10b34c382c81908afa6362d7bd10b4cc382d124dcb3292c2c78cd8af832a2cc1880b1a0282bd0078b2e3142cb1880b580282bc8078b2a92c2c60cd0af032a2d48cd0b4ef442ca30e0aee636ad33d10b50c3f2d330e0b2692c2bb0ca8adc01c2ba0d00b163342b68ca2b452502d1bd2cb44f442b980d0b140282b60070b3ec3c2cf0cd0b3c9402cfbd30b3a3342cd3d10b28c382c498d8b0e3282cb8ca0b0c634aca3d10b28c38acdbd16b32f442d0310cb38c3f2cdb0e4b32c38acc250eb2c93f2cc24dcb2c9332caa4b4b2692c2c28ca8b20f442ba18d4b166292c49880b106202c38c50b0c620ac5bd10b16c38ac4bd10b12c382c424b2b0e6422c398d8b0c620ac7bd10b22c3f2c7b0e0b1c92cac69908b1a6362c61880ae63292c50c74b0a3142c0b0f0b00c3c2c19920b0263c2c03d30afaf442bbb0e0ae89362b8a4b0ada6362bd98f2aeef442bbb0e0ae092caba3d10ae8c38ab8bd10ae2c382b824b2adaf442b6b0e2afcf45abe3d10b04c432bfb0fcafcc392be30e2af4943abca4fcaf49372bca4ccaf092d2bb24b2aea63f2ba98ccae662a2b9189cade620ab70d08adc3362b60caab60f45ad73d10b6ac432d8b0fcb60c392d730e2b5a943ad5a4fcb5a9372d5a4ccb5492d2d2a4b2b486432d218dcb4262b2c91880b0802a2b58078ac72502aa253ca8292c28f993ca2e62b2871880ad201e2b3b120acc3412868c50ac2f542a024b0a60659286188032a31429fb0e0a1692c2b1c940ac0f482a5a4b4a7c92c2979934a2c62b28518806ac32b0f70c7c3283142af9904a126200c98c50a7a92c2af1904a2a62b28418806aa32b0f68c7c3243142ae3d10a7892c0c88c50ab8f4429da4b0abef452af3d10abac3f2adb0e0aa664329d18803200082b0bd14ac0f442a9190ca9a63f2a51884a7262028f0d0cab433528a0c7ca0e31427d010c6a801f0f6004c31e0082830c50a706202ac18d4a9262129b9880aae3352898c7ca0a314a7c01049f20351a9807c3d60130c70020aa2f542a98cd4a083140c68020aa32502a830e0a906202938d34a063140c60020aa955c2a93150a9ec482a39880a4c3592810c503160082a6bd50a8c3482a20cf0a90c482a33d10a88f442a5c940a94f542a4bd28a8e94e2a280f0a8603029fc940a0292c29fc940a7af48292a534a0092c0c51880a6a33d2998cc4a7894127fa4b031262029e3d10a76c3829ebd10a7463527f188031031429c18d49fa6200c38c50a6af44299bd10a832502a03d14a7cf4429cb120a6ec3e2909934a3264327e188030c31429b00fca680312990094a5cf54296bd20a4a92c295bd10a4892c295bd10a4692c2973d14a5af4429630fca54c38294190ca446202943150a4ec482923d20a48f44291b0e0a4af442913120a60f45297bd10a52c48293190ca4262028ebd50a3b25028e30e0a346200c28020a34c4828fd570a3cc5428db120a326200c20020a24c4828ac950a22c4828ac940a25250288bd10a2f55c28b4940a28f54289bd28a2093c285c940a0292c284bd50a172502843d20a0092c0c198809fe92c0c11880a12f452843d10a0864327f188030231428318d49fa6200c00c50a08c54281b1209fef4827fbd10a032502803d109fcc4827eb0f8a1d250286bd2ca18f452853d10a0ec48282b0f8a0464327e18802fe314a7d49509f4c5427cb1229f0c3c27c2520ad12502b2bd2cac8f452b13d10ab2c482ab30f8aaa64b2a7190ca9863f2a11884a626202900d34a303432878c7c9f631427b810c69c01f0f3004c2fc00827731249c8c3826c24b099833625a0ca89e2f44273b0e49c6c3826ea4dc9ae92c2658cd896632a27a00dc9e602b2713d109acc382651908964636278bd109dac3f27330e49c2c3826e24dc9aa92c2648cd896232a26a188098802825780789d83342758cd09d8f44275b0e09d492c2698c509dd250276bd109a462027480a095c01e2619900984640273c9409ccf44268a4b09823342568ca89c4f4426830e09586362713d1099ec3825598d89c8f45271bd109c2c3826fa50c99c92c2550ca894032826fa4b097e02a24f807095034025f0cd093c3282538d0097a33424e8ca09b603426ec9409b8f4426d312894c03425e00a093801c26b3d109a0c3825d98d89acf44267b0e097463625c0ca09a632825b98d09a0f44267b0e09b0f4526bbd109aac3826a250c9a493f268a4b499c92c25b0ca8994f44263b0e098692c25418d497c62925d9880994f4426330e098492c25398d497a62925d188098ef4426330e097262025c0c50986f4426130e096e620260252097cf4425eb0e0976f4425d30e097292c25c190896e6202663d14996f44264b0e099093f262a4b0988642260988097e3432530ca497831d25b0c50964f4425630e095093625224b093c6362593d10956c38253a4d894692c24e98d89606482563d10956c3825124b09406422543d1094ec382523d10946c3825124b094062024f3d1093ac3825a3d14966f44258b0e095e94325724fc95a92d25524b095263f25318a894a627250988093e34224e0ca89eaf452793d109e0c38277a50c9d093f272a4b49c092c26f190c9b262b266988096a02a24d807a8d3250234bd10816c381f924b0932632a3849468d1250248bd3c90ef4b2383d148d0f44a16312c858c3f20530e07e292c9db193c76c64312198d472a6291c0988093001ea33bd128ccf441c00c5092893ca32c9408def4424b24d081292c24a98d07e06202498cd46fe3142433d20918c54248252081092c1f7988091e34d1bf0c502fa008242bd208b0c542423d20906f4824130f0919250240b0f091694924524b07dc6201eb0d3472831d1be8c502f8008248d57091d25424030f08ae955225a55091a949244a52080e92c1f698807aa3591208ca472631d1be0c502f60082434960908c4822b3120908f4423fb0e090693d23da4d890492c23b98d87d86201e98d0472431d1bd8c502f400824349408fcc3822aa524894948242a4f490293c23d24d880c92c23b18d87d66201e90d3447e3291c88c746f43140bc80208fec3c23f3d308fa03023db0f08f4c4ca373d108dc92c23b98f08ecc4ca36bd108da92c22499206f2314239a4f090f55ca364940900f4c2363d108f8c3822a2554890954a15252485493d23ca4d88f093420e24c480892c23a98d88e86341f518807a23592390cd447c3291c80c746f03140f2804c2f000823731008da94023855728c9250237bd588d8f4a229b15488ec54214b0f4806c381f4a4b07a065911e98d471e6291bb98802ee31423580788c72502013d107d0c3811e250471c9351bb24b08d202a233b1008cc940231c9408a4f492233d20802f441f3b0e079e94d11da50471a9351baa4b02ec6202303d508d1250232bd2c8c8f452313d108b4c4b228b12488ac48a1ab10e856c3fa0ab0f8820c3920030e27f29431f324b079c64d9da990c74e63711c98d473462b1c618a46e86209ab0d0c3c831f0ba8c508c204322f80dc8bc02b22e807c8b8013a2d49408b4f441b98c508acf4822abd208b0c5422b31208ab258229494081ef4422830e07ca92c1d0190489c6351c498a46e46200ba0c528a12502283d106e2620a27494089cf44a13a52884e93ea29c9468a325022bbd3c8a8f4b229bd148a2f44a17313a850c4ba13312885cc4221430fc84cc3e20730e089e92c1f2188276634f1d98d0c73c3352268ca471031d1b80c502e600822530f08863291b78c502e40082208ca46dc3140b880206da3142253d308926341f198808803291b60c502e000821f98d46d66200b78c507c4c3821f25046d492c0b7188088cf441f0a4b087a6351cc98ac6d262021c0cac3c631f0b68c50884c3c220b0f088894822124f0882f4c21f3d10876c381f024b02d8314a1dbd10876c38a1fbd1687af44221b10c880c3f21fb0e487ac38a1e24fc87893321d24b07be6200b5802287125021c3d1288ef45a22bd10896c4322430fc88ec39222b0e27ee6431fb98dc7bc6209d90d0c76433721c8ca473031f1b40c526a40431a900dc86e01f0f1004c2d400821a4950842c3c21a494084093020fb0f0862f44217a52083c930217bd2086b250219bd50864f4a2183d2085c95420ea4c0842f4c212b1207ba6202138cd46ce3140b4802084893421230f084af48211a4d083ec3820da4b0842f4421030f883cc3c20ca4b0836c3c20d00c0832c4021655708572502153d28852f44214315484cc54211312883ac40206b0e083894a20c24b07b86201df0d6473833520b8ca470e31d1b30c502d00081fb25047b692c20a18d46ca6201a88d042ce31420a3d107b462020abd107e86351ec98808263291cb8c7c6c83141a780d482401f0f0804c2cc008207bd5281f250207bd128212502083d1081cc54a06b12881ac3ea014940804f441b1a4b081602a204495080cc3c2033d3080a0342014940802f440d6b0e077a94d1c324d46c492c06218807fe34d1fe0caa7fef441ffb0e27f8f441fe30e0815250a04bd2e806f45a003d10812c4b203b10c808c3f201b0e4800c380d624b077864d9d5990c7566371c298a46c26200618c507fc04d9fe810c7fa0371fd80787ecc3c1faa4c06c03141fb3d107eac3e1af8c507f32501fc3d287ee9541fa24c06bc3149f449407d0f441aea4b07e402a1f630f07df2541f5b0f07dc9481f624f07d6f4c1f1a5507c4f481f449407cef441f2b1247c2c489edb0f835ac381dda5344549351ae24b02ca6209f2c9407caf449eeb1287bac3e1f13d107c09351ada4b02c86209f03d107c0c389f0bd107c6c3f1f0b0e07be6291ad18802c63141eeb1507b6f441ed18a46b26200b10c507e32509f83d2e7d2f459f33d107e0c4b1f6b10c7d4c3f1f4b0e47ccc381f225247bc9489ee24fe7b293e1ee24cc7b29320d624b077064d9d4990c75263711398a46b06200b08c507a8c3c1e5a5207a6c3c1e5a5207af2541e930f07949541eb252079293c1e4a4f07a8f481e425207a693c1e93d3078e9541e3315078af481e7bd1079ac491e2312077ac381dda4b279b2501e6bd1277ec4a1dfb0f8792c3c1e430f07969481e4a4f0790f4c1e2bd10784c381dd24b2784f441e130e278cf459e23d10794c431e3b0fc78cc391e230e278693f1e1a4cc78292c1dc988077ec549debd1077ac381dd3122774f441dd30e2776f441ddb0e07729489e83d1679cf441eab10c7a2c3f1e830e479cc381e625247809489df24fc77c9331de24b07706201d7b12075cc481d8b120762c541d7c94075cf441d6a4b07546200b0002075493c1db557076b2501da3d287669551d9255076093d1d624f075692c1d498802be0081d33d52746f481d0315274d2501d33d10746f441d130e073e9489cea4fa7412501d03d1273ec481cfb0f073ac489d3c94074ef441d2b152748c4a9d0b120748c3e1d0b0f073c9549ce252873893e1ccb1527332501ccbd127352501cd3d107309549cba52872e93e9c7494071cf441c930f0722c3c1ca192072463c1c8bd3071d2501c6bd10716c381c4a52470c92c1c20cc83be31d0af0c52716f441c5b0e27132501c4bd1270cf441c330e2708f441c230e072b2509c7bd16718f441c9b10c720c3f1c7b0e4718c381c524b07106499c398fc70e6331c298807060260ef00442ba0089bb49406ecf441b1b0e06ba92c1c018d06f6c3c1bf49506f4c3c1b7a5506fa9481b725206f693c1b699206f4f4c1b625506f26341b5b1506d4f481bb49406eaf441b931246d2c489b2b0f86c4c381ae24b02b86209b949406e4f449b3b1286cec3e1b8a4b06dcc3c1b73d306da6341b53d106b692c0ad98826d6f459b4bd106dec431b630fc6d6c391b4b0e26c06431b018dc6b46200ad0c506cec541b2bd106be6351ac98802b23141b1c9426c4f441b130e06c09541afa4c06b6c489adbd106b6c381aec9426b8f441ae30e06b49489aca4f86b29321c0c9426fef4b9bbbd166e8f441bfb12c6f8c431bc30fc6eec391ba30e06e694b1b825246d09489b324fe6c893e1b324cc6c89321b0a4b26bc6431af18dc6b06200ac0c506ab2541a8b0f06ab2501a824c06a2f441a830f86ad2501aa3d506a6f4a1a9255069e93024bc942924f4ba353d168b6f44249312c910c43238b0fc8d4c3922db0e08b294b226252486c948a16a50e82c93fa08a4f885a93720b24cc82293220624b47f492c9f9990c7e66371ec188076e34d9d40d0c7503371cd8cac44c3291cb0c7c70431d1ab8c5269c0431a700dc3ba0130ab802069804c18900706972541a4b0f066262018f807862201c1a430e06606201a300d868403418f007862001c1878ca0690f4c1870ca068cc4c1a1b10068692c1978c5267ef441a230e068494019fa4b065c31499f4940692f4c19f3d1068ec38196988068a0361a080d063a01e186807067e3401860ca267925019f3d2865892c9930d3063832a1858ca0614634195b0e063663618498d067031c99c007061032818d0ca065492c19c30e065262019e3d14676f4499aa50c65092c9928d0063232a1830ca067404319c80ac66e01018b0ca066804018a807066b250199bd2a64804c18a0070660c3c1978cd065e9401983d3065c334991993065432899500a0654c38195bd126446401948072658f459943d10662c43196b0fc658c3919430e26423401908cd06466201911880646c3919130e064cc39192b0e06483371908c5063cc3c18f3d30636f4418c24b262c64218d0076630f4418c30e062cf4418ab0fa638f4598cbd1063ec4318eb0fc638c3918cb0e062e62098a0d086283361893d2062093017e0c5061e92c17d8c5061ec409863d10620c4018630e061c92c17d0c52614f4418630f860263117c98805f092c18530e4612c3898298de60463317f98845ee62018400dc60e01f182bd10608c3e1813d10602c3897fbd105fec3817f01205f693017db1005f0c3817b0cf65ecf4417b30e25f2c3997bb0e05f893717d24cc5f292d17ba4b05ea03d985b0e660cc38188a4dc61a933185a4b460c92c9818cde6003331818cac60032717e8c545e831499ebd1666cf441a5310c680c3f19eb0e466cc38999190c664637193988264004019000d062601e179807258f25195fc9405d8f4f1723d2c58ef4515fbd1255ac4f952312c55ac4315230fc52cc3914730e24dc94b13724fc486936112a4cc42c92c10298da57cf4495ebd1051a62095e494058cf4417824d451892c17798d05dc334171bd205d0954145988051492c1758d305c4f48170bd205c0c3c17449405bec3c144a4b05ce6201020ca82ac00817655705d525416f30f051092c17499245cc64812098a842a6201018ca82aa008171c960594340170a5205c2f4416eb0e050e92c16b98d85c06201698cd840432a16780d82a8008171c9405b8c3814324b05c463d16f98f05ac63611f98a84286201690cd840232a16700d82a600816ea4f05b8f4c16d80905b263c16bb0f05acc4c962bd1058a92c1698cf059a02816931305980289623d1058892c142988059e33c16680a059a64016731305980281654942586f44161a4b05c955c96149405bcf4c1613d105b4c3816c24d450892c93619244d863d16a98d85a863412f18c447c62a10918805a23361680cd040032a16580d85920340f280ac2a4008162a5005886401618d0058f55c95dc94058cf561613d28544c3d141b0e04d693d11ea4d842292c0ff98d82a231416080d85752501413d10478c4210830e03fc94215f250057a64015d4940502f4411db10841ec380fea5082a062015fc940578f4b15dbd14572f44159b12e558c43951b0fc52ac3914030e04f494b93ba50e4da93f92b24f849a93711ca4d844893310ca4b441c92c0fe18da3dc3430f20cdc29e31415c010c56e03715b00ac56a01315924d05606349593d10564c389583d10560c38959c940566f4415898a055e328154a520550948154c940550f4414a24b054e6200a7002055b55c1564940556f4a149a4b055463d15318f041a6200a68020536334150a4d053c63414d0cd054093414e98d0532334150bd10540c3814f3d1053ac3814dc940534f4414cb0e054955c151c940544f4492a192853e62814e0ca053002811531003f29401488cc052893c948bd10522c3814b557252b25014abd12526c4e149b10a4a694a129a4f844e9340fc18d252404a14900f85200249414940504f4410630e051a634145993050ec3c145495050cc3c144a52050e93c1433d3050a6341414940502f4492930f8416c380a618804fa33193ebd104fac381474942518f4b941bd16500f44146312c510c4314230fc506c3914030e04f294b93524fe4a293e13524cc4a293210524b029631413f812e4fc03f13f00cc4f802593d49404f4f4413cb0e04ed254138b1204ce93c13b49404cc63013298c04c893c139bd104c663013124f04e2f4413098c04ef25013abd504e8f4a1393d204e093c13018c04cec4c134a5204d2f4813130f04c8c3812e18804c4c3812d98804cef4413331204cac3e131b0f04c293012c98804be63411198904b8c3c12da4c04b403012ca5004dd55c136c9404d8f4a135bd104d4c3813425284c0940122a4d844493210c24b04bc64a12e98d84b06200fb8cd829400812930e04a09360f50d0429231412a98a04a4f440a40c504a0f4412b3d104a893f129a4b44a292c12798a83ce0350f000ac28e0081263d52492f48110a4c24992501263d1044062410f989043c93010ea4c0492f4412430e248c63e10e189048cc48926c94049af44125b152494c4a923b120494c3e123b0f248a64a12298f843662491e4940478f4412030f047ec3c121252048093c11fbd3047925011dbd10470c4991ab0f645cc3c11630e045492c0a30c5047403291c4940470f4491a3120468c3c919b122462c38118a4b0462c3c11abd10468c48119b0f8464c3c11824b045292c0a28c5045cc3811418802880089163d10458c38914b0f0452c389153d10454c3891424f0450930121c94247af4591cbd10482c4311f30fc47ac3911cb0e046e94991b24fe45e93d916a4f046c933117a4c445a930115a4b044e6200a18020442c400fb19004469340fa8cd243cc3c10f30e043a92c910bd10442c38110252243e93e90e24f043e93210e24c044b55c9124940448f44911252844493e10da4d03e833490cc940432f4490c252843093e9084940420f4410630e0428c3c10a3d30426034108494041ef44105b0e03e69361040cd8419250905bd10416c389043d10410c3810b4942422f459073d1042ac4310930fc422c3910730e241a943106a4dc41492c0f918aa41204310480dc40e02a8ff49403fcf4410130f0402c3c1020d2040433c100bd303fd2500febd103f6c380fca4b03ec6250f998803e23320ef8ca42843148fdbd103f6c388fcbd103f2c380fa98923ecf440fb30e23ea63e0fa98ca3e6f440f9b0e23e2f440f8b0e040b2508ffbd163f8f44101b10c400c3f0ffb0e43f8c380fd24b03f06208fb8cfc3ee3330fa0c643e43140f800983bc01d0a080203db2540f524f03db2500f498c03d06300f53d103d2c480f430f83dd2500f63d503d6f4a0f398c03c6f540ef98d23c72500f1bd123bef440efb0e23c92500f2bd2c3c8f440f131523c2c4a0f0b0fa3c064a0f018f83bc328178c9425daf4b9603d16568f44176b12c5cac4316430fc580c3915a30e055c94b952a50e52e93f152a4dc52e933147a4b44f692c13c192e4de64392b98fe49c63e13798dc4ae63312718c848862b11318a843462710b988440c6200f78caa3cc0430f300dc3ba02b0a0002036a92c0be8ca83b72540ec30f036892c0d018802f632a0aa8c783b40480ebb0e036692c0cf98803a63360bc8ca82a631e0ebbd303a8c4c0ea31203aaf540e9b13239ef440e7a4b239d2500ec3d3039cf440eb30e036492c0cf18803a43360e88cd02f032a0a90c7839e6408e6494039cf4a0df30f4362c380cea4b232a64e0bb98d82a262a00900720260280d83d10338c380bb25082a09360e38ca638e0290e3bd1035ec380cda4b0398f450e5bd12388c438dfb0fc372c390d730e23549430d224dc33492c8ca19082ea6360a798aa27e33e0e5010c3920370e400ac38c01d0e10d2027c33c0e13d103892500e1bd283326208c58d3829a31e0e080f027a0300de98d03786340debd10378c380dfc94037cf440dd8ca02ca9400dc0c62370f440dc30e23732500dcbd102c26340db803036b2540d9b0f0366f4c0d83d10330c388c5250829893689e18f835a3190d780a635af440d6b0e2362f458d73d10368c430d930fc362c390d730e23509430d424dc32e92c8c3190830c6360a598aa27633e09d8cc835800d0d38d2027433c0d3bd103552500d4bd2835092c8c20d382be32a0d300f02720300a319002bc6340a118a034633c8d1bd10346c388d24940348f440a18cd02ba3280a08c703440300cfb0f033ef4c0ce3d10330c388c1a5082b893689c18f83360298cc3d10330c388cebd16334f440d0310c33cc3f0ceb0e4334c388cca50c3329370cba4b22fe6420bf98d82b062a89b8cf826e3320c9bd50324f480c524b03066200c4a4b03226410c11880322f440c9bd14324f440c6990c3106200c80cd43023140c398803003140c6b150318c480c4bd20312f440c53d10310c480c3b0f830ac480c13d20304f440c1bd10302c480c030f832af450ca3d1031ec480c730f83166430c318803083430bf8c502f4c3c0bec9502f2c3c0b925502f89480b8a5202f493c0bcbd302e09540b7b1502dcf480bb3d102e8c490b6b1222cec3e06230e02ca92c0a318d42bc6290ae18822e92500ba3d122d2c4a0b4b0f82e2c3c0b8bd302dcf440b224b02d86350ad98822d8f440b630e22def458b6bd102e4c430b830fc2dec390b6b0e02c66200b58ca42b43140b4b1502cef440b118802b23140b231222c8f440b230e22caf440b2b0e02c69488b124f82c49320b024f22bcf440af30e02b6c488adbd102b6c388ae3d102b8c380ad25222b293e0aca4ca2eef458babd102f6c430bc30fc2eec390bab0e02e69490b525222d093f8b324f82d09330b324c818692c0b098822be3430af8cdc2863290ae8c742b03140aa30f02a6c3c0ab19202a863c0a9bd302a0f440a630e229293e0a324d82846360a718f2298f440a630e229093e0a424c8292f440a424b228ac3c0a2b0e228cf440a330e228893c0a224c2284f440a130e22a2f458a7bd102aac430a930fc2a2c390a7b0e229a9430a6a4dc29692c8a518fe28e63e0a518cc28e6320a198a828232a09f3104278c3809d250427092c09b0cd826832a09f3d10278f4409d3d10270f4409b3d10268f4409fbd1027a93509da4b027263509b988026a02a099807a39af458e2bd103b2c430e830fc39ac390e2b0e23809438dd24fc3809370dd24cc36c92d0d5a4b234a6430d298dc34262b0cb18822fc3420bf0cd82ae32a0a00c7a26403e09900ca22ef45885bd10256c43092b0fc22ec39085b0e21d6943870a4fc1d6937070a4cc1aa92d060a4b222cf458853d10254c4309230fc22cc3908530e21d494387024fc1d493707024cc1a892d06024b210464304118dc0e062b02f988026001e884bd100bc3148843d1017e62088abd1620ef44089b0e21d264386f98fc25c629069988417c6200968ca40ba314091b0f0244c3c05ea4b00b8620095807817862006918841766200948d040b6314008006c2552500943d2024293007a192c1a262105d188013434d0378c7c0b431409380f401e01b091bd30244f4c05ca4b00b2620092807817092c02c188024601e0913d1024092c07998fc23c62b068188416e62004c0d0423632b0370c7c0ae314007006c16c92c02b1880240c4005aa4b00aa62008f3132222f44088a4b00a831408db132220f4408824b0168620092494221ef44090b10021ec3808fa4b01e464b08e98ac238629067988416662004b8d3423432b08c8ca40da31f0298c50030025006806e20d25005930e00a492c08b80a8224f48882bd1016292c0289880224f44088a4d416092c08818d40a06208823d1009e314881bd1015e92c08b494022af4b08a3d16204f44089b12821ec3e078a52e1d094386f24fc1b493106724b415c92c04b193610264303618ac09c6208140cfc04a3310060c9c21c02a0868078202f44056b0e020cf450803d121cec4386eb0fc19ac3905630e2100943035a4dc09a92c08580a820af44084a4d415692c08418d4098620083494020af4a86db0f4154c3804aa53409692c81318f420803608180a8152f4402530e02020360803d101e0c3f06630e4150c3804a25040d4937024a4b001663307d8cdc1ee32b87d80de1ee02b07f804c14e92c02418801fa33d07dbd101f4c3e065a4b008e62007c8cc41eef4405330e0214f44083b0fc204c3907f30e01de93f87324de1b893306524b414a92c04999060fe63703498ac08c6208138ccc01432707e00dc1f002b07b007c1e6c3c079bd301e0f4407718a408a6208773d101dcc38878bd161def4407a310c1e4c3f078b0e41dec380768c74088314073c94008662007580781cf250064a4b012464d02118801c833d0118cc419062083d8d040823140723d101d5250074bd2c1d0f450733d101cac3e063988012234d83d0d0c08031481200fc1c603101100941bb25001f98801c201e06ec9401b6f4404819341b262901f18801b6f4406c18a407a62006cbd101b0c3807049401bef4b06f3d141b8f4406d30e011e34d83c8d0c1ae31d01e0c5219b250066bd1007692c06a80a81a525406830f01a0f4c066c940198f44864b10811c94d03224d407492c8630cf818831a06580d4192f4406430f80726200633d100706208623d10188c3806a49421a6f4b8673d16194f44069b12c1a2c43067b0fc19cc3906530e218e942063a4d811a64d83c190c0f063703198a406e62086280f818a032061803a15af44056b0e2164f458563d1017ac4305cb0fc164c3905630e20ee94303ba4dc06c92c06080aa156f44058b0e017e62901a9880170c3c05e190406862005ec940176f4805ba4c011664d0199880170f4c05c3d1016c92c044990406462005b31001732508583d1016ec4005830e016a92c044193416862901898801652508553d10162c4a05830f810e94d01824b00406310508cc415e02a054bd1005ec3805680d8152f44043310405cc380563d10156c3f05530e4150c38042a5060ec937016a4b20426330520cfe14433304f0c6c14e03705300ae148f4405230e005892c0513d10142c38015a4b014002a84f3d1013cc380603d1217cc3f85730e614ac3805f24fc174937059a4cc15c92d052a4b010864183a18dc0e862b015188203e33300f8c9c14603f84f80cc13e02704e803c1329300461880136f4804c24c01166200451880132c3c0449880130c40044188212af44043a4b010cc3804ab0e4128c3884924de12093304724b410a92c0493d10120f448473d1011cc3804524c0118f48044a4c0114c3c044b10010cc38843b0e610ac38045a4dc110933043a4b410a92c84b30e6126c3804d24dc12e93304b24b412692c84898de11e63304898ac11e627046988410862004049400ee92c04049400ec92c0398cf403a33103e19040ea62003eb1200f8c3c03da5200ef25003b3d100eac3e039bd10105250040bd140fef4403f30f80f464303c98fc0f062103a188203c03f03900c4038025004806e0d7250035bd100dcc3c0373d300d72500353d120d0c3e03330e00c892c0310cc40103250343d120ccf4403330e20c8f4403230e20c4f4403130e00e12508363d160d2f44037b10c0dac3f03630e40d2c38833a4f80ce932032a4b00c6620030809400e0198293d1609af4402e310c0b2c3f02930e409ac38821a50e07e93f021a4dc07e93301da4b406c92c8263d100a2c3802f18a406a62002c30f006862002e49400b6f4802ba4c006662002c3d300b0f4402b24b006462002b31000b32508283d100aec4002830e00aa92c02a18a40626200294942096f44028b1280a0c3e01ea4c406092c00d18c409e02a0253d1005ec380253d1005cc38026bd10098c3f025b0e4092c38022a4fe08493781f24cc07492d016a4b2036633003189c09003702380ae08af44022b0e00872500213d10082c3e01c988007f25001f3d1007ac3801dc942074f4401d30e207294201ca4da07003e01c00ca05ef44017b0e0068f4801924c0064c40017bd1005cc3801b3d1206ac3f81830e605ac3801aa4fc066937018a4cc06092d016a4b005803f81580cc05602702fbd120bac3f82730e608cc3802ea4fc0b4937029a4cc09c92d02324b008863f82018de07863302018ac07862701b988405462080c8ccc0323270028c6c04cf44011b104042c3800ea50403692c00b8cd802a32a0098c5004cf4401030e003492c011bd10042f4401030e003af4400dbd10034c3800bbd1002af44009bd10050f45013bd1004ac38012250c04493500fa4b003c64300e18d403262000c00f802c02a00a0078024008008495001cc3c0073d30016f4400424d400c92c0020caa010f4400430e200cf4400330e2008f4400230e2018f458053d1001ec43006b0fc018c3900530e201264300498dc00e629002988000601e097bd12258c3f88630e61eac3809624fc24c93708c24cc21892d07aa4b01d863f87118de1ac63307118ac1ac62706118841386200418d060e23370388cac0c031f0148c52022033008809c00401b4353d130c2c3fc06b0e6fdcc38430a4fd0b4937413a4cd01a92d3f724b0fa663fbe198def306333e198acf306273b51884e1862036a8d06d5c3373570cacc9631f2db0c50ad403fa7b00de93403327b00ac9340271a6807c5e401b0ee004c262009000802000003f 19 6 13 12 1 6
def s48Data : (Nat → Nat × Nat) := fun i => decodeNode 12 25 0xf435bd100058710d262986261fc32b0e2194c670ca32986261c43180a618927e00201e86092842dbd12174c7f0ba34185c7a442da4dc00403d0b325082800f42bbd12159881050c408544964143d121418710a2c4c850315c14007a13a4a1098c3884c314c143d12119871092c4c8464a642398a611865705125084261c42118ce108653050f558311a0c1fbd520c5e89062c4983861e41d8cd60e9891070c38838626418b1520d187906894c834314c18a5320c865306202b82800f417c9420a5897052c3882c624c14c9420a987105202982849980080aa09a4a101c6418231a0c11bd2e039e8b01c93581e31ac0f0cd607989501cf448127a240d30e206926b024f4481761c40b98d6049e89026c4981361c4098cd604987d01c02a80e00f407004a03925a00202a80c7a23f7a4d6019e890126358067a24038cd601987efdf2507fd620c00a506004c83002f4a7fd01b3fe80a9ff403cffac397ef01b3fdbd11fe4026ff2c387ef01bbf7bd11fd587cfea02b7ef7a23f9807dfbde88fe063e7f0009bf7a4b0005886fa8f4c7ea49a3f518d1fa987efa8c397d47a23f3b0e1f51886fbcf4c7e461fbef30e5f79e88fc2c387de61c3efa4b1f7863afa8c437d57a63edb0fdf55872faaf447d861c3eab0e1f59258faa01d7d431f8008079f4a4a0f88c487d01a0be70105f39e96f88f457c49283e5bd11f1066af900357c861f3e23121f15290f8a6437c43158008079f0a4a0f326407bf1a0bdfbd2de6403cf7af457999283dc807dee4026f72f447997a23dbb0e1e664a0f5af457ad9283d9bd11eb5e88f62c387ad7a23d730e1eb9258f5a31d79900f3d5c941e69e96f34f4579a9283d3bd11e69e88f4ac3879a4a5bcd4941e81e88f4092c7a04a4bcd24fde6a4a0f36f4479b61c3cda4b1e6803af326270010153cbc941dad268f28635794625bb59935e4a4a8f20048790621bb5d571e1de98f0ef4c78c61c3c3b131e2926cf0e93478731abc3b0fddad880f0af4a7830153c1b0e5dae4a0ef2f457799283bfbd11de4086ef2f4477c01abbc80adde403eef2c3876b9283b93d15dca4a0eeaf4477231abb9b0f9dc926ced6f4476c7a23b78079db1e88eda01276c0193b59884004054ed2f4470d61c3b398a5d94652eca93f70d9283afbd11d88c82ec2f4875f01ebafa4ddc34054ebb25074e7a23adb101d39880eb292c74e6263ab98add3a4a0ea8c38754314ba73d51d45898ea232b74e9283a78ca5d39266e1b2507427a2ba124d5d24c6ae92c4a7427a23a2a4d5d14c6ae8ac3e7420153a10079d0925ae1a0367407a2395a4d5cf4c6ae7ac3f72b92839c3d29ce006ce7002a73861cb958109cd9e88e6801373461c3958cf5cc806ee56f44730015b95bd11cb127ce5832572c00fb95a4b1c3587ee4ef4472861c39380fdc364a0e30f45718928391bd11c61e88e42c3871801538f80f9c61e88e3a02a7187a238d8079c61e88e32008718013b86c951c59886e1cf4c71461fb8730e5c39e88e22c3870e61c38780a9c3801ee1a6200017a238518fdc29e90e129376d661c38318cdc19878e0ac40700314b8030e1c09890e02029700499b6b3d15bf925adacc396fb61c37da4b1b59e8adf0f446f8315b6b3d15bc1e88de0f446f17a237924b1bc9290de201d6f0313b6b4951bb9886dcaf486ec7a6375b0fdb95872dcaf446e861c372bd11b9926cdca6216d67a2371bd21b8926edaec386e061e36fb101b79266dae92d6d761cb6d30e1b69258daef446d8013b6b9881b586820032506af7a5b57bd15abe4a0da2f446af31ab6700d5b3987cd5e64b6afaae3634941b25870d92c486c661e3632521b18c86d5e93c6c400eb6198fdabe4a0d74f4a6ba62435eb0f1af5290d7a94e6ba7a235d80f1ae8c42d5f2506b07a2b584941ad9e88d60c3e6b001fb583d11ac8062d6000f6b03103578cac0064a0c989346ac625b265571a9e4a8d4f2506a84a4353b10d932ab8d372506a47a634dbd31a89870d36c4c6a049b34da4d1a6d898d3a63669b31a34db0fd932ab8d2af5669562034b2501a59e94d2ac3964c9283453101a49e96d14f4568a928347bd11a28086d1403768a015b45004da29870c98f446884a5b264941a15e94d0a93764caae33fc9419fde88cfef4468062033fa4cd931e88cf6f4467c014b3da4c9931e88cf292d64c928337310d9b9e98ceac3f66e61cb3749419c5e88ce2c3866e61c33780499b9258c992506697a5334bd119a9260cd263764c92832e312d9724a8ccac4365c7a6331b0fd971872cb925065f7a232fb0e1971e88cba93265c3103263d11951e88cb2c5465461f32a3d11955870caac3c654015b260041949e88c9ac3865019a326bd11938080c9a02764c18f800bd116dd870c92629647194b23a4fd6de4a0c88f4864449badbc9418cde88c82c4063362031fa4b18cd898c7a62b63392831d30e18e8c52c66f5463662431bb1318d8656c67250634194b19a4cd6de4a0c4cf4b6267a2b1324d58b4c6ac5ac4a6267a2314a4d58a4c6ac52c3e626015313007989925ab6ef4461249ab1118d588987ec2525061d7a530e80d9874054c3ac396127a230d004d869870c240376127a230b30f9858056c24f4461349f309807d849258b6ec436077a6306a4d1834c68c1ac3f60761cb03bd11829870c0ec3860818eb0398fd6de4a0bfaf4b5fd7a2afec941809e88bfac3e5fd6242ff25217f8c86bfa62b5b79282f819017e9e96be0f455f09282fbbd117c1e88beac385f09282f8bd117c5870be231d5f0313adbc94176d268bdac4b5db92a2f501217a9886bb6f4c5e749a2f3b0fd76d872bb72505e27a22f100d5789870bb72505de7a22ef30f977926cbb6f445dc0192ed98856dde88b7093f5b89282eabd2175407abaa9375b89282e7bd11749880b9ec405d04962e7a4cd6e24a0b96c4a5cb61f2e5a4b56e1e88b86c3f5c361cae1bd11719870b860375c3015ae1a4b16e1870b8203f5b89282ddbd116ed870b7603e5bb0042dd809d6e1870b7201b5b83102db8c50005886ad6f4c5b24a02d980d16c987ead6c3956b7a22d7b0e15ad26ead60285ac499ab5a4b55ac668b52c3f5a67a22d3b0e1699258ad663756b7a5ad13d11688c56ad6c435937a62cea501678668b3ac3f59361cac9bd11669870b269375931942cba4cd64d25ab26c385944962c998815ad87eb0af4459061c2c2a4b1614c6cb0a62058561c2c58c75615870b0c92c58631b2c31881618628b0a02a56b3242c1b10d5b0c78b02f4c58061fab630e55b1e88afac3856c31e2bda4dd5b1266ad892d56c61c2bba4b15b0c66ad8c385743152b6189d5b1870ae092c5703102b60cd95b1870ada32a56c00f2b580fc00403cad32504f76242b38d05599e969eef454f79282b1bd113dde8aab4f4455a7a2aadbd1156d87eab6f4455c61c2ad8cd55698909ee63555719aaabb0f93dcc969ef55c54f19aaa9b15153e4a0aa0c385506242a7990d3ddea8a9a63f4f79282a1bd5150de94a86c485484a72a1bd11518078a86f445440182a198853de4a0a64f4553292829fbd114c9e88a74f4453b61c29d98d54e9890a6463553861f29900fd4c9e88a6a0315327a229980954c8c409eef455217a2290bd154a9e88a54c3f52a7a2295b0e14a9890a42c54527624293990d485e88a44f4452361c291b121488c40a4234d4f7aae28cb1514664a0a38c3851c62428cb121468c40a323434f7aae28849414424a0a2af545107a52884941445e88a2293c51018fa7bc9413f1e969f8f454fc928285bd113f1e8aa10f4450862427e18d541987c9f8c54503624281990d3f24a09faf444fd7a227fb1213f587c9fa6204fc18a27bb1513e18909f09484f8021a7b80ac005e8a9360374f3015a79bd1126de889e2c3849b4a1a4dc9413a5e889d2f444ea61c27524b13a80509d293f49b9282733d1139925a936f454e17a2270bd113898709c292c49b49626f990d26e4a09b4f444da01a26db129368c56936f454ce7a22673d1135987099c9434ce194269a4fd33925a99cf444cf61c267a4b1338c40936f454b67a225b3d1132987096c93f4b67a226330e131925896c6424b67a226130e1308c4096c9484c01a1a5b3d112f587097a31d4b67a225bb0e12dd25896e6424b731025b8c512d8054936f4549c7a224e3d112c98709386484b04a1a4e24fd27125a938f444ab61c255a4b1270c7e938f444a761c25398a9270c4e938f444a261c25124b1288c409386204a01a124e3d1127587093a32a49c00f24d809c004c6493201e4989281a724d124cc6892693c49419aa49b12cd3aab89129484901a6a47c95122529291325048a4a4a4524b1229290912c4334eaae239494120527a902f4448249ea4124b1209278902f4c47261e23fbd311f40608fac3847261e23db1311e926c8e493447231e23bb1311d8c6c8e463447249e2398cd51c987e69d55c46b7ab235b1011b52808daf4a46b00f235b0e4d380548d325045c6202332501199e968b8f4545c928231bd111700868b8f5446001ba2e00ad17003e8b801345c61c1a73d1116929669cc544587a7a26b12115a4b08aaf4b44d7a2a26c941149e8889af44450496226bd1113865289a94934e621a1bbd31124c68892c3f43761ca1bbd1111987086e948444621a1d24f1109e98882c3f43a61ca1d3d110f987087493343a61c21da4b10e865286ef4443800fa1ba520d3a4a085d2504347aa2173d290b9e88862f4842e7a4217a5510b926e69d55c41792820bbd2905de8882ec5541719aa13b15105de90846c3c42449a211b12905de8883cc3e41e61c20fb0f107988082e94a41761e20d00c106988083292c417194a0ba4ccd39e88824f44414194a09007d04926469cf4440d7a2207b15103587c81a92d34e015205c940fed8967f72544086219fdbd3101406880ac3f3fb61c9fdc941005e88802c383fb61c1ff8134fec06e7f6c383fc00f1fda4b0d3a4a07e8f4a3f44aa1fa3d10fd587c7ea9303f431b9a700a8fca4a07b2c4b3d992a1f72520fb98867b293c3ec7a61f5b0fcf658727b32503e77a21f3b0e0f65e887ca9493d961f9efbd10f898707bec383e03149efa520f658a87ba9333d97a21ed18a4f692647b262034e92a1eb2520f59886770f483d349e1e9bd30f4987e770c393b87a21e7b0e0ee1e8879a9493b84a41e5b10cf05278792f4c3c861f9e0b0e4f05e8878ac383c14999e0b0e0f092587829483b862a1dfa4ccee187077a92c3b861c1dcb0e0ee92907726203b81a69a75570ea64a0752f4a3a94aa9d4a550ea58a876293d3a99281d6bd10eb525875a93c3a94961d4a4f0ea8c4075233734e7a21ce3d10e998a8738c3e39c7a21d130e0e89878738f4439f61e1cfa550e7189073a93e39c1959a73d10e5de8873295439749f1cb8c7cd3a4a07066483946219c198f0e49e98722c3f38361c9c1c940e35e8871ac3838361c1c5a4b0e0de887126493833199c1b0e0e18c40706c383840131c18c74d3a4a06b06343806259ac4950df52906fac4335849e1bdbd30de4c686f2c3f35861c9ac4940dd5e886eac383584a59ac3d10dc52586e29493586219b4bd30db4c686dac3f36961c9b4bd10da98706d294835862a1b3a4ccd61e886ca9323589281b130e0d892586b095435f4981af98dcd624a06b2c3835961c1ada520d652646b262035818a1a74940d3e4a06aaf5434f7a51a7a550d3de886a0c3e3504981a780dcd3803e00204c34c92a1a5b10cbcde98682f4c34861c1a0b130d1806c682c383424961a1a500d08068682c3f2f31a019fbd28cf98725e6f453377a219b810ccdc05666ec3833800819bb0e0bce4a06660403347a519998dcbcd886650f4c32e4a01978cd0cb987e650c393287a2194b0e0ca8038652c38328310179b0e4c8587064233732161c99130e0c886286420342f362198a3d30c7987e628c393147a218d0074c69870628c3831831018a3d10c5587c62a33631400f179bd20c4926e5e8c4030e620187a4b0c392665e8c3e30c49697a30e4c1d87060e03730700f983a4b0bd1e88608c3e30419597a3d10c058706023272f461c17f0120bf862a5e89372f562017da4ccbd525a5eac382f849617ab0e0bd807a5ea3142f400e179806c0064a03ba9352ee31a1770cd0bb98963bb55c2e61a6175c950b98c925cd2502e73101739920b998863bb55c2c992816f98f4b7de885c06202e031e16fbd30b252785baf4c2db01216db0e0b24c785b29352c961e16bb130b58c6c5926342c919e169b130b4866c5923342c919e167b130b30c8059a0282cc01b164c940b28068592c3f1ddaae160bd58b052805866402c31a0161bd28b0406c582c391dd92815aa500af4c8057af4b2b57a295ac940ae9e8856a0432b501b95a80acad402656ac381dd7a2157b0e0ac8c5055ec382b0194157a52c776ab854d2502a67a515318f4a9a4a054ef442a731015398f0a9926e3bb55c29892814c3d10a61e88540c382a031414c3d10a7587053a32829892814cbd10a658705320282984998eed570a41e8852093c29462114800f8a418705220242904968eec9409f0c6851ac4b27c326145c950a25290512c4327c49e143bd30a14c6850ac3f27c61c93e4940a05e88502c3827c02593e00cc9f18704fa02527c4960eebd109e58704f264b1dd92813849409d9ea84e0f4a2707a2139bd209c1e884e293c27031b8eed5709624a04b0f4a2587a212c30e0961e904d294a2587a2130b12098587c4c2c3826461e130b0e09892604c294025831a12f9928960c6c4b0c3c25a49812d00c09692804b26202583198eebd1093cc504aa93f24f496927bd1094925849ef4425031512798c8775e8848af4424c62a122b0f8915e88490c3824861e122b120918c7c48a62b1dd928113a52090988644e93c2407a611fb0fc89d87244f25023a7a211d00c88e987044ef442384a4913a4cc89de88460c4823061f11830f08c187846292c230498913b0e08b926044ec3822c496113b0e08a187045293022831011398a8776ab8436f4421b49a111a4f886d87043894821c49910e30e087525843a93021c49a10d989c775e8843093e2183108eec94081d88640ef4c21301a109b0fc81d87240f25020f7a2107b0e081d26e40f25020b61c105a4b081c06e40ec3820801510398807764a03e03482046218f80cf0809e98402c3f1f061c8f849407f5e883fac381f061c0fda4b07c18703f26201f01998f830e07d4c643ea3191f061c0f98c507c18703e20261f01950eec94079e4a03daf541e77a50f3bd107a18903d0c3e1e83180f380dc775e963bcf441de7a20f1b15077987c3bc63e1de61c0ef8ca07780563ba01300192a0ed0120769886264f4c1d17a60ebb0e0745ea83a6c481d46260e98cd87446683a2c3f1323200e7bd28739872264f451c67a20e3010c71806e38c02b1c67a20e380747198702652501c17a50e0bd107080783829371329280ddbd106ede88378c381bc1940dda4cc4c9e8836ec381b80060dba4b44ca4a836ac431ac7a60d9b0fc6b1872358f441af0148d7b0e06b187035a00d1ac4960994940699e9434c92c1a67a20d380f0698c6e264f441a261c0d180c0688c56264c431977a60cfb0fc65d87232ef4419b0148cdb0e065d26e32ec381984960cb98804c9e8a2fef4417f7a28c83d10641e883223351906240bfb0f85fd8a8318c4818c3218bfbd1061de88312c4818761f0c398805fd89030a34317f7a20c03d10609890300c3e18018a0bf8cd84ca4a82f894817c6218ac24f05e9e982f2c3f15861c8ac3d105d98702b0f441744a48ac310c5ade982e2c3f16b61c8b5bd105b98702d6c3816c1948b5a5205618a82d29331587a20b3a4c85618702c4c381644a40b124c8588c402b093c16019b8ac30e057863a2b0c3815961c0ada5205652642b2314158195099192055988628263c1547a60a9b0fc505872282f4415061c0a098f053926e282c3814c4960a098cc505e8829092c1483190a0b0e051187028a9301443150a0b0e050865428231e1327a2099bd104f926a266f4413c496099bd104e8c6a266f44138310099bd104d8054266f4413400f09980c84c801200201e1307a200118a44b465225a93f00200f095c94049c682252f4812701e893a4dc00803c24b25011900f091bd10489880232c4012049608cb130478c5623262911962608d8cac46465223293300201508bc940435e9621af4510d625086bd1044126a22063511061f08680a843403c21a92d002015085bd103d926a21063510861f87b494040de94206036103015081b0e43d806c202f440ff00987fb0e03d867a1fa0370f67a207cb0f83e46621f202b0f67a207b807c3d9258004c430ed7a6079b0fc3b58721daf440f061c076b0e03b863a1da63f00200f075c94038de961c6f450e3928073bd1038d87c1c6f440e401887198ac00803c1c32500d77a586bbd1435e4a01baf440d77a206db0e035de881b0c380d818e86b989c0080541ab2500c3625861c950349886186f4c0d061f861b0e430e4a0196f440cb01a865b0e030de88190c3e0c849b061bd10318064186c380c40070619884008054182f4409d31485fa4fc2764a01766410bc7a405da4dc2764a0168f440b862005a31002d92581686290b449984ec9402bd89415ec3e0af015057a4b427406c15af440a661f85330e4299e88152c380a601b85300ac29925813ac380a401f84ebd1028187014002a0a001384eb0e027801e13a6200027a404da4dc211878132c4009849984224b4211872128c380944960423d10248c56108f4409031384230e0238c42108f4808c49b842b0f0229880112933085496842b0e021925810a6200841a080149401c9e8a0e52500807a203930f81c98900f6c3c07b4a403d990c1c8c7e0e462107292803abd101d587c0ea6200727a203980c41c8656005250061621830bd301b987e0c2c390619280353d101a98700c2f44068499030b0e01992580c2c38064310030b0e018804a0c231f0027a201518a417927e05525005b7a402da4dc0aa4a00a8f4405862002a31001592580a8629054499815494013d89409ec3e04f015027a4b40a9e8808ec3f04761c823bd1012987008e037047015823a4b00a987008a63f02a928020bd1010587c08262b02a92801ebd100f587007a62702a92801c30e00e126c0700320383108153d100ad27e056f4803449b815b1000c926605692d02b7a201730e00b925805603f02b01381598800a8628004f450127a20093d100998700249430127a2011a4d4049e88040c38020496009190c049e8803a6350127a200d30e0068c4002403e0127a200b80a8049e8802a01e0127a2009802004804e005254010621801bd3003987e006c390037a2005b0e000cc6e006c38008314801b0e0018c40006c3800400f001806c00801000203f000 i
def s48Tags := dagTraceTags s48Mask 99 (dagTagBases s48StockWords 0x3ffffffffe0000000000000007ffff80003ffffffe00000000ff800ffe07ffe0003fff80001f0f01e03cc003ff07fe0ffc001dd03a0477f07e1fff3f007f8047f8fffd01f03ff01ffffff 0x3dfffbff766006100602080406777e82003f9cbbb82020c070ad820dfa076b44041f2f16098f0b216432c8c1dc06900ab0004cd21a444270660aab290415000018033400700ca098d5295 99) 11 s48Data
def s48States := dagTrace s48Mask s48StockWords 11 s48Data
def s48Move0Map (i : Fin 64) : Fin 64 := Fin.ofNat 64 (permuteAxes [0, 1, 2, 4, 3, 5] 0 i.val)
def s48Move0Inverse (i : Fin 64) : Fin 64 := Fin.ofNat 64 (permuteAxes [0, 1, 2, 4, 3, 5] 0 i.val)
def s48MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 64 → Fin 64) × (Fin 64 → Fin 64))) := [((moveSchedule moveStages [9]), s48Move0Map, s48Move0Inverse)]
def s48Moves := dagMoves s48MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48Autos : DagMovesOK s48Mask s48Goal 64 s48Moves := dagMovesOfCheck (by decide +kernel)
def s48Check := dagCheckNode s48Mask s48Goal s48Chart (dagKnownCloses s48Goal s48Cuts) 2156 s48States s48Moves s48Links s48Sample s48Tags
def s48RootAt (token : Nat) : Bool :=
  let s := rootState s48StockWords 11 token
  !dagAllowedRoot s48Witnesses s.2.1 || dagLocal s48Mask s48Goal s48Chart (dagKnownCloses s48Goal s48Cuts) s ||
  dagRef 2156 s48States s48Moves s48Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48RootBlock0 : treeBlock 0 64 s48RootAt = true := by decide +kernel
theorem s48Roots : dagCheckRoots s48Mask s48Goal s48Chart (dagKnownCloses s48Goal s48Cuts) s48Witnesses (dagRef 2156 s48States s48Moves s48Links 0) s48StockWords 11 = true := s48RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48Block0 : treeBlock 0 16 s48Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48Block16 : treeBlock 16 16 s48Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48Block32 : treeBlock 32 16 s48Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48Block48 : treeBlock 48 16 s48Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48Block64 : treeBlock 64 16 s48Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48Block80 : treeBlock 80 16 s48Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48Block96 : treeBlock 96 16 s48Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48Block112 : treeBlock 112 16 s48Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48Block128 : treeBlock 128 16 s48Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48Block144 : treeBlock 144 16 s48Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48Block160 : treeBlock 160 16 s48Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48Block176 : treeBlock 176 16 s48Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48Block192 : treeBlock 192 16 s48Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48Block208 : treeBlock 208 16 s48Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48Block224 : treeBlock 224 16 s48Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48Block240 : treeBlock 240 16 s48Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48Block256 : treeBlock 256 16 s48Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48Block272 : treeBlock 272 16 s48Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48Block288 : treeBlock 288 16 s48Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48Block304 : treeBlock 304 16 s48Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48Block320 : treeBlock 320 16 s48Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48Block336 : treeBlock 336 16 s48Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48Block352 : treeBlock 352 16 s48Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48Block368 : treeBlock 368 16 s48Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48Block384 : treeBlock 384 16 s48Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48Block400 : treeBlock 400 16 s48Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48Block416 : treeBlock 416 16 s48Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48Block432 : treeBlock 432 16 s48Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48Block448 : treeBlock 448 16 s48Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48Block464 : treeBlock 464 16 s48Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48Block480 : treeBlock 480 16 s48Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48Block496 : treeBlock 496 16 s48Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48Block512 : treeBlock 512 16 s48Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48Block528 : treeBlock 528 16 s48Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48Block544 : treeBlock 544 16 s48Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48Block560 : treeBlock 560 16 s48Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48Block576 : treeBlock 576 16 s48Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48Block592 : treeBlock 592 16 s48Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48Block608 : treeBlock 608 16 s48Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48Block624 : treeBlock 624 16 s48Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48Block640 : treeBlock 640 16 s48Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48Block656 : treeBlock 656 16 s48Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48Block672 : treeBlock 672 16 s48Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48Block688 : treeBlock 688 16 s48Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48Block704 : treeBlock 704 16 s48Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48Block720 : treeBlock 720 16 s48Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48Block736 : treeBlock 736 16 s48Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48Block752 : treeBlock 752 16 s48Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48Block768 : treeBlock 768 16 s48Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48Block784 : treeBlock 784 16 s48Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48Block800 : treeBlock 800 16 s48Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48Block816 : treeBlock 816 16 s48Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48Block832 : treeBlock 832 16 s48Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48Block848 : treeBlock 848 16 s48Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48Block864 : treeBlock 864 16 s48Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48Block880 : treeBlock 880 16 s48Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48Block896 : treeBlock 896 16 s48Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48Block912 : treeBlock 912 16 s48Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48Block928 : treeBlock 928 16 s48Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48Block944 : treeBlock 944 16 s48Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48Block960 : treeBlock 960 16 s48Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48Block976 : treeBlock 976 16 s48Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48Block992 : treeBlock 992 16 s48Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48Block1008 : treeBlock 1008 16 s48Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48Block1024 : treeBlock 1024 16 s48Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48Block1040 : treeBlock 1040 16 s48Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48Block1056 : treeBlock 1056 16 s48Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48Block1072 : treeBlock 1072 16 s48Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48Block1088 : treeBlock 1088 16 s48Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48Block1104 : treeBlock 1104 16 s48Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48Block1120 : treeBlock 1120 16 s48Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48Block1136 : treeBlock 1136 16 s48Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48Block1152 : treeBlock 1152 16 s48Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48Block1168 : treeBlock 1168 16 s48Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48Block1184 : treeBlock 1184 16 s48Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48Block1200 : treeBlock 1200 16 s48Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48Block1216 : treeBlock 1216 16 s48Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48Block1232 : treeBlock 1232 16 s48Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48Block1248 : treeBlock 1248 16 s48Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48Block1264 : treeBlock 1264 16 s48Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48Block1280 : treeBlock 1280 16 s48Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48Block1296 : treeBlock 1296 16 s48Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48Block1312 : treeBlock 1312 16 s48Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48Block1328 : treeBlock 1328 16 s48Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48Block1344 : treeBlock 1344 16 s48Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48Block1360 : treeBlock 1360 16 s48Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48Block1376 : treeBlock 1376 16 s48Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48Block1392 : treeBlock 1392 16 s48Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48Block1408 : treeBlock 1408 16 s48Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48Block1424 : treeBlock 1424 16 s48Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48Block1440 : treeBlock 1440 16 s48Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48Block1456 : treeBlock 1456 16 s48Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48Block1472 : treeBlock 1472 16 s48Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48Block1488 : treeBlock 1488 16 s48Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48Block1504 : treeBlock 1504 16 s48Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48Block1520 : treeBlock 1520 16 s48Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48Block1536 : treeBlock 1536 16 s48Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48Block1552 : treeBlock 1552 16 s48Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48Block1568 : treeBlock 1568 16 s48Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48Block1584 : treeBlock 1584 16 s48Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48Block1600 : treeBlock 1600 16 s48Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48Block1616 : treeBlock 1616 16 s48Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48Block1632 : treeBlock 1632 16 s48Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48Block1648 : treeBlock 1648 16 s48Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48Block1664 : treeBlock 1664 16 s48Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48Block1680 : treeBlock 1680 16 s48Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48Block1696 : treeBlock 1696 16 s48Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48Block1712 : treeBlock 1712 16 s48Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48Block1728 : treeBlock 1728 16 s48Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48Block1744 : treeBlock 1744 16 s48Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48Block1760 : treeBlock 1760 16 s48Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48Block1776 : treeBlock 1776 16 s48Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48Block1792 : treeBlock 1792 16 s48Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48Block1808 : treeBlock 1808 16 s48Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48Block1824 : treeBlock 1824 16 s48Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48Block1840 : treeBlock 1840 16 s48Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48Block1856 : treeBlock 1856 16 s48Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48Block1872 : treeBlock 1872 16 s48Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48Block1888 : treeBlock 1888 16 s48Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48Block1904 : treeBlock 1904 16 s48Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48Block1920 : treeBlock 1920 16 s48Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48Block1936 : treeBlock 1936 16 s48Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48Block1952 : treeBlock 1952 16 s48Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48Block1968 : treeBlock 1968 16 s48Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48Block1984 : treeBlock 1984 16 s48Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48Block2000 : treeBlock 2000 16 s48Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48Block2016 : treeBlock 2016 16 s48Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48Block2032 : treeBlock 2032 16 s48Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48Block2048 : treeBlock 2048 16 s48Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48Block2064 : treeBlock 2064 16 s48Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48Block2080 : treeBlock 2080 16 s48Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48Block2096 : treeBlock 2096 16 s48Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48Block2112 : treeBlock 2112 16 s48Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48Block2128 : treeBlock 2128 16 s48Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48Block2144 : treeBlock 2144 12 s48Check = true := by decide +kernel
theorem s48Verified : treeBlock 0 2156 s48Check = true := (@treeBlock_merge 0 1072 1084 s48Check (@treeBlock_merge 0 528 544 s48Check (@treeBlock_merge 0 256 272 s48Check (@treeBlock_merge 0 128 128 s48Check (@treeBlock_merge 0 64 64 s48Check (@treeBlock_merge 0 32 32 s48Check (@treeBlock_merge 0 16 16 s48Check s48Block0 s48Block16) (@treeBlock_merge 32 16 16 s48Check s48Block32 s48Block48)) (@treeBlock_merge 64 32 32 s48Check (@treeBlock_merge 64 16 16 s48Check s48Block64 s48Block80) (@treeBlock_merge 96 16 16 s48Check s48Block96 s48Block112))) (@treeBlock_merge 128 64 64 s48Check (@treeBlock_merge 128 32 32 s48Check (@treeBlock_merge 128 16 16 s48Check s48Block128 s48Block144) (@treeBlock_merge 160 16 16 s48Check s48Block160 s48Block176)) (@treeBlock_merge 192 32 32 s48Check (@treeBlock_merge 192 16 16 s48Check s48Block192 s48Block208) (@treeBlock_merge 224 16 16 s48Check s48Block224 s48Block240)))) (@treeBlock_merge 256 128 144 s48Check (@treeBlock_merge 256 64 64 s48Check (@treeBlock_merge 256 32 32 s48Check (@treeBlock_merge 256 16 16 s48Check s48Block256 s48Block272) (@treeBlock_merge 288 16 16 s48Check s48Block288 s48Block304)) (@treeBlock_merge 320 32 32 s48Check (@treeBlock_merge 320 16 16 s48Check s48Block320 s48Block336) (@treeBlock_merge 352 16 16 s48Check s48Block352 s48Block368))) (@treeBlock_merge 384 64 80 s48Check (@treeBlock_merge 384 32 32 s48Check (@treeBlock_merge 384 16 16 s48Check s48Block384 s48Block400) (@treeBlock_merge 416 16 16 s48Check s48Block416 s48Block432)) (@treeBlock_merge 448 32 48 s48Check (@treeBlock_merge 448 16 16 s48Check s48Block448 s48Block464) (@treeBlock_merge 480 16 32 s48Check s48Block480 (@treeBlock_merge 496 16 16 s48Check s48Block496 s48Block512)))))) (@treeBlock_merge 528 272 272 s48Check (@treeBlock_merge 528 128 144 s48Check (@treeBlock_merge 528 64 64 s48Check (@treeBlock_merge 528 32 32 s48Check (@treeBlock_merge 528 16 16 s48Check s48Block528 s48Block544) (@treeBlock_merge 560 16 16 s48Check s48Block560 s48Block576)) (@treeBlock_merge 592 32 32 s48Check (@treeBlock_merge 592 16 16 s48Check s48Block592 s48Block608) (@treeBlock_merge 624 16 16 s48Check s48Block624 s48Block640))) (@treeBlock_merge 656 64 80 s48Check (@treeBlock_merge 656 32 32 s48Check (@treeBlock_merge 656 16 16 s48Check s48Block656 s48Block672) (@treeBlock_merge 688 16 16 s48Check s48Block688 s48Block704)) (@treeBlock_merge 720 32 48 s48Check (@treeBlock_merge 720 16 16 s48Check s48Block720 s48Block736) (@treeBlock_merge 752 16 32 s48Check s48Block752 (@treeBlock_merge 768 16 16 s48Check s48Block768 s48Block784))))) (@treeBlock_merge 800 128 144 s48Check (@treeBlock_merge 800 64 64 s48Check (@treeBlock_merge 800 32 32 s48Check (@treeBlock_merge 800 16 16 s48Check s48Block800 s48Block816) (@treeBlock_merge 832 16 16 s48Check s48Block832 s48Block848)) (@treeBlock_merge 864 32 32 s48Check (@treeBlock_merge 864 16 16 s48Check s48Block864 s48Block880) (@treeBlock_merge 896 16 16 s48Check s48Block896 s48Block912))) (@treeBlock_merge 928 64 80 s48Check (@treeBlock_merge 928 32 32 s48Check (@treeBlock_merge 928 16 16 s48Check s48Block928 s48Block944) (@treeBlock_merge 960 16 16 s48Check s48Block960 s48Block976)) (@treeBlock_merge 992 32 48 s48Check (@treeBlock_merge 992 16 16 s48Check s48Block992 s48Block1008) (@treeBlock_merge 1024 16 32 s48Check s48Block1024 (@treeBlock_merge 1040 16 16 s48Check s48Block1040 s48Block1056))))))) (@treeBlock_merge 1072 544 540 s48Check (@treeBlock_merge 1072 272 272 s48Check (@treeBlock_merge 1072 128 144 s48Check (@treeBlock_merge 1072 64 64 s48Check (@treeBlock_merge 1072 32 32 s48Check (@treeBlock_merge 1072 16 16 s48Check s48Block1072 s48Block1088) (@treeBlock_merge 1104 16 16 s48Check s48Block1104 s48Block1120)) (@treeBlock_merge 1136 32 32 s48Check (@treeBlock_merge 1136 16 16 s48Check s48Block1136 s48Block1152) (@treeBlock_merge 1168 16 16 s48Check s48Block1168 s48Block1184))) (@treeBlock_merge 1200 64 80 s48Check (@treeBlock_merge 1200 32 32 s48Check (@treeBlock_merge 1200 16 16 s48Check s48Block1200 s48Block1216) (@treeBlock_merge 1232 16 16 s48Check s48Block1232 s48Block1248)) (@treeBlock_merge 1264 32 48 s48Check (@treeBlock_merge 1264 16 16 s48Check s48Block1264 s48Block1280) (@treeBlock_merge 1296 16 32 s48Check s48Block1296 (@treeBlock_merge 1312 16 16 s48Check s48Block1312 s48Block1328))))) (@treeBlock_merge 1344 128 144 s48Check (@treeBlock_merge 1344 64 64 s48Check (@treeBlock_merge 1344 32 32 s48Check (@treeBlock_merge 1344 16 16 s48Check s48Block1344 s48Block1360) (@treeBlock_merge 1376 16 16 s48Check s48Block1376 s48Block1392)) (@treeBlock_merge 1408 32 32 s48Check (@treeBlock_merge 1408 16 16 s48Check s48Block1408 s48Block1424) (@treeBlock_merge 1440 16 16 s48Check s48Block1440 s48Block1456))) (@treeBlock_merge 1472 64 80 s48Check (@treeBlock_merge 1472 32 32 s48Check (@treeBlock_merge 1472 16 16 s48Check s48Block1472 s48Block1488) (@treeBlock_merge 1504 16 16 s48Check s48Block1504 s48Block1520)) (@treeBlock_merge 1536 32 48 s48Check (@treeBlock_merge 1536 16 16 s48Check s48Block1536 s48Block1552) (@treeBlock_merge 1568 16 32 s48Check s48Block1568 (@treeBlock_merge 1584 16 16 s48Check s48Block1584 s48Block1600)))))) (@treeBlock_merge 1616 272 268 s48Check (@treeBlock_merge 1616 128 144 s48Check (@treeBlock_merge 1616 64 64 s48Check (@treeBlock_merge 1616 32 32 s48Check (@treeBlock_merge 1616 16 16 s48Check s48Block1616 s48Block1632) (@treeBlock_merge 1648 16 16 s48Check s48Block1648 s48Block1664)) (@treeBlock_merge 1680 32 32 s48Check (@treeBlock_merge 1680 16 16 s48Check s48Block1680 s48Block1696) (@treeBlock_merge 1712 16 16 s48Check s48Block1712 s48Block1728))) (@treeBlock_merge 1744 64 80 s48Check (@treeBlock_merge 1744 32 32 s48Check (@treeBlock_merge 1744 16 16 s48Check s48Block1744 s48Block1760) (@treeBlock_merge 1776 16 16 s48Check s48Block1776 s48Block1792)) (@treeBlock_merge 1808 32 48 s48Check (@treeBlock_merge 1808 16 16 s48Check s48Block1808 s48Block1824) (@treeBlock_merge 1840 16 32 s48Check s48Block1840 (@treeBlock_merge 1856 16 16 s48Check s48Block1856 s48Block1872))))) (@treeBlock_merge 1888 128 140 s48Check (@treeBlock_merge 1888 64 64 s48Check (@treeBlock_merge 1888 32 32 s48Check (@treeBlock_merge 1888 16 16 s48Check s48Block1888 s48Block1904) (@treeBlock_merge 1920 16 16 s48Check s48Block1920 s48Block1936)) (@treeBlock_merge 1952 32 32 s48Check (@treeBlock_merge 1952 16 16 s48Check s48Block1952 s48Block1968) (@treeBlock_merge 1984 16 16 s48Check s48Block1984 s48Block2000))) (@treeBlock_merge 2016 64 76 s48Check (@treeBlock_merge 2016 32 32 s48Check (@treeBlock_merge 2016 16 16 s48Check s48Block2016 s48Block2032) (@treeBlock_merge 2048 16 16 s48Check s48Block2048 s48Block2064)) (@treeBlock_merge 2080 32 44 s48Check (@treeBlock_merge 2080 16 16 s48Check s48Block2080 s48Block2096) (@treeBlock_merge 2112 16 28 s48Check s48Block2112 (@treeBlock_merge 2128 16 12 s48Check s48Block2128 s48Block2144))))))))
theorem s48Blocks : treeBlock 0 2156 s48Check = true := s48Verified
theorem s48Known : Known s48Cuts := extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s9Stock) s8Stock) s7Stock) s6Stock) s5Stock) s4Stock) s3Stock) s2Stock) s0Stock) s36Stock) s35Stock) s34Stock) s33Stock) s32Stock) s31Stock) s30Stock) s28Stock) s27Stock) s26Stock) s25Stock) s24Stock) s23Stock) s17Stock) s16Stock) s15Stock) s14Stock) s12Stock) s11Stock) s45Stock) s44Stock) s22Stock) s21Stock) s20Stock) s19Stock) s10Stock) s47Stock) s43Stock) s13Stock) s46Stock) s42Stock) s41Stock) s40Stock) s39Stock) s38Stock) s37Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48Stock : Lower s48Mask s48StockWords s48Goal 12 := by
  apply lowerDag _ _ _ _ s48Autos _ _ _ s48Known _ s48Roots s48Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s48StockWords; decide +kernel
  · decide +kernel
  · simp only [s48Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end PEqualNP.Outside.V_meta_79149__k12

open PEqualNP.Outside.V_meta_79149__k12 in
theorem PEqualNP.Outside.V_meta_79149__k12 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18368752041467635880 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18368752041467635880 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t := by
  let raw : List (BitVec 64) := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
  let goal : BitVec 64 := 0xfeeaeaa8eee8e8a8
  have root : Lower (fullMask 64) (raw.map BitVec.toNat) goal.toNat 12 :=
    hcsLowerEq (by decide +kernel) (by decide +kernel) (by decide +kernel) s48Stock
  let circuit : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.and, [1, 3]⟩, ⟨.or, [0, 6]⟩, ⟨.and, [2, 4]⟩, ⟨.or, [0, 8]⟩, ⟨.and, [3, 5]⟩, ⟨.or, [1, 10]⟩, ⟨.and, [9, 11]⟩, ⟨.or, [3, 5]⟩, ⟨.and, [4, 13]⟩, ⟨.or, [2, 14]⟩, ⟨.and, [7, 15]⟩, ⟨.or, [16, 12]⟩], 17⟩
  refine ⟨⟨circuit, ?_, by decide +kernel, by decide +kernel⟩,
    fun t h => hcsLower (n := 6) raw goal 12 _ (by decide +kernel) (by decide +kernel) root t h⟩
  intro gate member
  simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

