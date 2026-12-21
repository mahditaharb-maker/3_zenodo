import base64
import json
import os
import ssl
import subprocess
import sys
import urllib.error
import urllib.request
from pathlib import Path

os.system("")

GITHUB_USERNAME = "mahditaharb-maker"
# GitHub's privacy-safe noreply email prevents GH007 email privacy errors
GIT_EMAIL = f"{GITHUB_USERNAME}@github.com"
PORTABLE_GIT_DIR = Path(r"D:\tools\PortableGit")

CTX = ssl._create_unverified_context()

def print_green(text):
    if "idlelib" in sys.modules:
        print(text)
    else:
        print(f"\033[1;92m{text}\033[0m")

def find_working_git():
    candidates = [
        PORTABLE_GIT_DIR / "cmd" / "git.exe",
        PORTABLE_GIT_DIR / "bin" / "git.exe",
        PORTABLE_GIT_DIR / "mingw64" / "bin" / "git.exe",
        PORTABLE_GIT_DIR / "git.exe",
    ]
    for path in candidates:
        if path.exists():
            try:
                res = subprocess.run([str(path), "--version"], capture_output=True, text=True)
                if res.returncode == 0:
                    return str(path)
            except OSError:
                continue
    raise FileNotFoundError(f"No working git.exe found inside {PORTABLE_GIT_DIR}")

GIT_EXE = find_working_git()

def get_auth_config(token):
    b64_auth = base64.b64encode(f"{GITHUB_USERNAME}:{token}".encode("utf-8")).decode("ascii")
    return [
        "http.sslVerify=false",
        "credential.helper=",
        f"http.extraheader=AUTHORIZATION: basic {b64_auth}",
    ]

def repo_exists(repo_name, token):
    clean_url = "https://" + "/".join(["github.com", GITHUB_USERNAME, f"{repo_name}.git"])
    cmd = [GIT_EXE]
    for cfg in get_auth_config(token):
        cmd.extend(["-c", cfg])
    cmd.extend(["ls-remote", clean_url])
    res = subprocess.run(cmd, capture_output=True, text=True)
    return res.returncode == 0

def create_repo(repo_name, token):
    api_host = ".".join(["api", "github", "com"])
    url = f"https://{api_host}/user/repos"
    headers = {
        "Authorization": f"Bearer {token}",
        "Accept": "application/vnd.github+json",
        "X-GitHub-Api-Version": "2022-11-28",
        "User-Agent": "Python-GitHub-Uploader",
    }
    body = json.dumps({
        "name": repo_name,
        "description": "Self-contained Lean 4 formalization and kernel axiom dependency audit of Diaconescu's Theorem (1975).",
        "private": False,
        "auto_init": False,
    }).encode("utf-8")

    req = urllib.request.Request(url, data=body, headers=headers, method="POST")
    try:
        with urllib.request.urlopen(req, context=CTX) as resp:
            live_url = "https://" + "/".join(["github.com", GITHUB_USERNAME, repo_name])
            print(f"Created new GitHub repository: {live_url}")
    except urllib.error.HTTPError as e:
        if e.code == 422:
            print(f"Repository '{repo_name}' already exists on GitHub -> proceeding to synchronize...")
        else:
            print("GitHub API Error:", e.read().decode("utf-8"))
            raise

def run_git(folder_path, args, check=True, extra_configs=None):
    cmd = [GIT_EXE]
    if extra_configs:
        for cfg in extra_configs:
            cmd.extend(["-c", cfg])
    cmd.extend(args)
    res = subprocess.run(
        cmd,
        cwd=str(folder_path),
        capture_output=True,
        text=True,
    )
    if check and res.returncode != 0:
        err_msg = res.stderr.strip() or res.stdout.strip()
        raise RuntimeError(f"Git command {' '.join(args)} failed:\n{err_msg}")
    return res

def sync_folder(folder_path, repo_name, token, already_exists):
    clean_url = "https://" + "/".join(["github.com", GITHUB_USERNAME, f"{repo_name}.git"])
    auth_config = get_auth_config(token)

    run_git(folder_path, ["init"])
    run_git(folder_path, ["config", "user.name", GITHUB_USERNAME])
    run_git(folder_path, ["config", "user.email", GIT_EMAIL])
    run_git(folder_path, ["config", "http.sslVerify", "false"])
    run_git(folder_path, ["config", "credential.helper", ""])
    run_git(folder_path, ["branch", "-M", "main"])

    run_git(folder_path, ["remote", "remove", "origin"], check=False)
    run_git(folder_path, ["remote", "add", "origin", clean_url])

    if already_exists:
        fetch_res = run_git(folder_path, ["fetch", "origin", "main"], check=False, extra_configs=auth_config)
        if fetch_res.returncode == 0:
            run_git(folder_path, ["reset", "--soft", "origin/main"], check=False)

    run_git(folder_path, ["add", "-A"])

    status_res = run_git(folder_path, ["status", "--short"], check=False)
    changes = status_res.stdout.strip()
    if changes:
        print("\nDetected changes to synchronize (R = moved/renamed, A = added, M = modified, D = deleted):")
        print(changes)
        # Amend previous commit if author email was blocked by GH007, or create fresh commit
        run_git(
            folder_path,
            ["commit", "--amend", "-m", "Synchronize repository structure and moved files", "--reset-author"],
            check=False,
        )
        run_git(
            folder_path,
            ["commit", "-m", "Synchronize repository structure and moved files"],
            check=False,
        )
    else:
        run_git(folder_path, ["commit", "--amend", "--no-edit", "--reset-author"], check=False)

    run_git(folder_path, ["push", "-u", "--force", "origin", "main"], extra_configs=auth_config)

def main():
    print(f"Using Git binary: {GIT_EXE}")
    default_dir = Path(__file__).resolve().parent / "diaconescu-lean4"
    raw_path = input(f"Enter the local path of the repository folder [{default_dir}]: ").strip().strip('"')
    folder_path = Path(raw_path) if raw_path else default_dir

    if not folder_path.exists() or not folder_path.is_dir():
        raise FileNotFoundError(f"Directory not found: {folder_path.resolve()}")

    repo_name = folder_path.resolve().name

    token = input("Paste your GitHub Personal Access Token (ghp_...): ").strip()
    if not token:
        raise ValueError("No token entered.")

    print(f"Checking if '{GITHUB_USERNAME}/{repo_name}' exists on GitHub...")
    exists = repo_exists(repo_name, token)
    if exists:
        print(f"Repository '{repo_name}' exists on GitHub -> synchronizing all files and moves...")
    else:
        print(f"Repository '{repo_name}' not found -> creating repo, then pushing...")
        create_repo(repo_name, token)

    sync_folder(folder_path, repo_name, token, already_exists=exists)

    live_url = "https://" + "/".join(["github.com", GITHUB_USERNAME, repo_name])
    print()
    print_green("SUCCEED")
    print(f"Live repository URL: {live_url}")

if __name__ == "__main__":
    main()
