# CI guard

`guard.yml` 是一个 GitHub Actions 工作流，push 时自动跑 `scripts/guard.py`
（检查 0 占位符、哈希与 MANIFEST 一致、工单分值一致；秒级，不需要 Mathlib）。

**为什么放在 `ci/` 而不是 `.github/workflows/`**：通过 API 写入 `.github/workflows/`
需要 token 带 `workflow` scope，当前授权只有 `gist, read:org, repo`。
安装方式（任选其一）：

    # 本地仓库里
    mkdir -p .github/workflows && cp ci/guard.yml .github/workflows/guard.yml
    git add .github/workflows/guard.yml && git commit -m "启用 CI guard" && git push

或者重新授权后由 API 直接写入：

    gh auth refresh -h github.com -s workflow

工作流本身只依赖 `actions/checkout` 与 `actions/setup-python`，无其它外部依赖。