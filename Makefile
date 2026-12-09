export PATH := $(HOME)/.elan/bin:$(PATH)

FLOW_DIR ?= ../FLOW
FLOW_LEAN_DIR := $(FLOW_DIR)/build/lean
FLOW_OLEAN := $(FLOW_LEAN_DIR)/Flow.olean
BUILD := build
LEAN_BIN ?= $(or $(shell command -v lean 2>/dev/null),$(HOME)/.elan/bin/lean)
LEANCHECKER ?= $(or $(shell command -v leanchecker 2>/dev/null),$(HOME)/.elan/bin/leanchecker)
PYTHON ?= python3
AUDITOR ?= $(or $(wildcard ../Auditor/build/auditor),$(shell command -v auditor 2>/dev/null),$(HOME)/.local/bin/auditor)
JOBS ?= 4

.PHONY: all lean fast-lean gauge-fast-lean test verify fast-verify clean

all: lean

$(FLOW_OLEAN):
	$(MAKE) -C $(FLOW_DIR) lean

$(BUILD)/lean/Phy/Noether.olean: Phy/Noether.lean $(FLOW_OLEAN)
	@mkdir -p $(BUILD)/lean/Phy
	LEAN_PATH=$(BUILD)/lean:$(FLOW_LEAN_DIR) $(LEAN_BIN) -DwarningAsError=true --root=. -o $@ $<

$(BUILD)/lean/Phy/HigherDimFrontier.olean: Phy/HigherDimFrontier.lean
	@mkdir -p $(BUILD)/lean/Phy
	$(LEAN_BIN) -DwarningAsError=true --root=. -o $@ $<

$(BUILD)/lean/Phy/ExactAme46.olean: Phy/ExactAme46.lean $(BUILD)/lean/Phy/HigherDimFrontier.olean
	@mkdir -p $(BUILD)/lean/Phy
	LEAN_PATH=$(BUILD)/lean $(LEAN_BIN) -DwarningAsError=true --root=. -o $@ $<

$(BUILD)/lean/Phy/Ame46SparsityHardening.olean: Phy/Ame46SparsityHardening.lean
	@mkdir -p $(BUILD)/lean/Phy
	$(LEAN_BIN) -DwarningAsError=true --root=. -o $@ $<

$(BUILD)/lean/Phy.olean: Phy.lean $(FLOW_OLEAN)
	@mkdir -p $(BUILD)/lean
	LEAN_PATH=$(BUILD)/lean:$(FLOW_LEAN_DIR) $(LEAN_BIN) -DwarningAsError=true --root=. -o $@ $<

$(BUILD)/lean/Phy/Noether.checked: $(BUILD)/lean/Phy/Noether.olean
	LEAN_PATH=$(BUILD)/lean:$(FLOW_LEAN_DIR) $(LEANCHECKER) Phy.Noether && touch $@

$(BUILD)/lean/Phy/HigherDimFrontier.checked: $(BUILD)/lean/Phy/HigherDimFrontier.olean
	LEAN_PATH=$(BUILD)/lean $(LEANCHECKER) Phy.HigherDimFrontier && touch $@

$(BUILD)/lean/Phy/ExactAme46.checked: $(BUILD)/lean/Phy/ExactAme46.olean
	LEAN_PATH=$(BUILD)/lean $(LEANCHECKER) Phy.ExactAme46 && touch $@

$(BUILD)/lean/Phy/Ame46SparsityHardening.checked: $(BUILD)/lean/Phy/Ame46SparsityHardening.olean
	LEAN_PATH=$(BUILD)/lean $(LEANCHECKER) Phy.Ame46SparsityHardening && touch $@

$(BUILD)/lean/Phy.checked: $(BUILD)/lean/Phy.olean
	LEAN_PATH=$(BUILD)/lean:$(FLOW_LEAN_DIR) $(LEANCHECKER) Phy && touch $@

gauge-fast-lean:
	$(MAKE) -j$(JOBS) -C gauge fast-lean

fast-lean: $(BUILD)/lean/Phy/Noether.checked $(BUILD)/lean/Phy/HigherDimFrontier.checked $(BUILD)/lean/Phy/ExactAme46.checked $(BUILD)/lean/Phy/Ame46SparsityHardening.checked $(BUILD)/lean/Phy.checked gauge-fast-lean
	@echo "[PHY] PASS (incremental): all 17 Lean 4 modules compiled & leanchecker verified"

lean: $(BUILD)/lean/Phy/Noether.olean $(BUILD)/lean/Phy/HigherDimFrontier.olean $(BUILD)/lean/Phy/ExactAme46.olean $(BUILD)/lean/Phy/Ame46SparsityHardening.olean $(BUILD)/lean/Phy.olean
	@printf '%s\n' "FLOW:$(BUILD)/lean:$(FLOW_LEAN_DIR) Phy.Noether" "PURE:$(BUILD)/lean Phy.HigherDimFrontier" "PURE:$(BUILD)/lean Phy.ExactAme46" "PURE:$(BUILD)/lean Phy.Ame46SparsityHardening" "FLOW:$(BUILD)/lean:$(FLOW_LEAN_DIR) Phy" | xargs -P $(JOBS) -n 2 sh -c 'lp=$${1#*:}; LEAN_PATH="$$lp" "$(LEANCHECKER)" "$$2" || exit 255' _
	$(MAKE) -j$(JOBS) -C gauge lean
	@echo "[PHY] PASS: all 17 Lean 4 modules compiled & leanchecker verified"

test:
	$(PYTHON) prototypes/phy_proto.py selftest

verify: lean test
	$(AUDITOR) scan -C . --bugs --strict
	@echo "=== PHY Track B: Lean 4 + Prototype + Auditor PASS ==="

fast-verify: fast-lean test
	$(AUDITOR) scan -C . --bugs --strict
	@echo "=== PHY Track B (Incremental fast-verify): PASS ==="

clean:
	rm -rf $(BUILD)
	$(MAKE) -C gauge clean
