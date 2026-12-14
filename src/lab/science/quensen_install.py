"""Install a paper-specific pin already obtained outside the study."""

import argparse
from pathlib import Path
import sys

from .quensen import install_pin


def main():
    parser = argparse.ArgumentParser(description="固定 NP03302 的本地内核验收锁")
    parser.add_argument("--lock-sha256", required=True, help="来自独立验收者的 verified.json SHA-256")
    parser.add_argument("--lean", required=True, type=Path, help="已核工具链的实际 Lean 文件绝对路径")
    args = parser.parse_args()
    try:
        print(install_pin(args.lock_sha256, args.lean))
    except (OSError, ValueError) as exc:
        print(f"INVALID  {exc}", file=sys.stderr)
        return 3
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
