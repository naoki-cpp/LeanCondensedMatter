// Share in-flight and successful requests; the next call retries a rejection.
export function cachedRequest(requests, key, load) {
  if (!requests.has(key)) {
    const request = load().catch((error) => {
      if (requests.get(key) === request) requests.delete(key);
      throw error;
    });
    requests.set(key, request);
  }
  return requests.get(key);
}
